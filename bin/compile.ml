(**
  Compiler executable for the Sequent language.
  
  Usage: 
    compile <src_file>... <asm_file>           -- compile to assembly only
    compile --link <src_file>... <exe_file>    -- compile, assemble, and link

  The source files make up one program, in their order: a file sees the
  files before it. One of them defines main. A file can include others:
  include Nat stands for the items of nat.mc next to it.
  
  Compiles source code through the full pipeline:
  1. Parse and desugar to Melcore
  2. Type-check in Melcore, and drop what main does not reach
  3. Inline small definitions, normalize and encode to Core
  4. Type-check in Core
  5. Focus to Focused
  6. Type-check in Focused
  7. Reduce, monomorphize and linearize to Axil
  8. Type-check in Axil
  9. Compile to AArch64 and write assembly to file
  10. (with --link) Assemble and link to executable
*)

module Pipe = Sequent.Pipeline

let ( let* ) = Result.bind

(* Path to the C driver, relative to the workspace root *)
let driver_path = "aarch64_infrastructure/driver.c"

let read_file (path: string) : string =
  let ic = open_in path in
  let n = in_channel_length ic in
  let s = really_input_string ic n in
  close_in ic;
  s

let compile_sources (files: string list) (output_name: string)
    : string Pipe.checked =
  
  (* Stage 1: Parse and desugar *)
  let read file = try Ok (read_file file) with Sys_error msg -> Error msg in
  let* program = Pipe.LangStage.files_to_melcore ~read files in
  
  (* Stage 2: Melcore type-check, then only what main reaches *)
  let* (decs, typed_defs) = Pipe.MelcoreStage.type_check program in
  let typed_defs = Pipe.MelcoreStage.prune typed_defs in
  
  (* Stage 3: Inline small definitions, then normalize *)
  let typed_defs = Pipe.MelcoreStage.inline typed_defs in
  let norm_defs = Pipe.MelcoreStage.normalize typed_defs in
  
  (* Stage 4: Encode to Core *)
  let* (types_ctx, core_defs) = Pipe.MelcoreStage.encode decs norm_defs in
  
  (* Stage 5: Core type-check *)
  let* (types_ctx, core_defs) = Pipe.CoreStage.type_check types_ctx core_defs in
  
  (* Stage 6: Monomorphize *)
  let* mono_result = Pipe.CoreStage.monomorphize types_ctx core_defs in
  
  (* Stage 7: Focus *)
  let* (focused_decs, focused_main, focused_defs) = 
    Pipe.CoreStage.focus types_ctx mono_result in
  
  (* Stage 7b: Reduce - inline single-use continuations *)
  let (reduced_main, reduced_defs) = 
    Pipe.FocusedStage.reduce focused_main focused_defs in
  
  (* Stage 8: Focused type-check *)
  let* _ = Pipe.FocusedStage.type_check focused_decs reduced_main reduced_defs in
  
  (* Stage 9: Linearize to Axil *)
  let* (axil_decs, axil_main, axil_defs) = 
    Pipe.AxilStage.linearize focused_decs reduced_main reduced_defs in
  
  (* Stage 10: Axil type-check *)
  let* _ = Pipe.AxilStage.type_check axil_decs axil_main axil_defs in
  
  (* Stage 11: Compile to Aarch64 *)
  let* asm_string = 
    Pipe.EmitStage.compile_to_string Pipe.EmitStage.AARCH64 output_name axil_main axil_defs in
  
  Ok asm_string

let write_file (path: string) (content: string) : unit =
  let oc = open_out path in
  output_string oc content;
  close_out oc

(** What is wrong with the program, each report with the lines of the
    source that it is about, and how many there are *)
let print_failure (reports: Common.Diagnostic.t list) : unit =
  let source file = try Some (read_file file) with Sys_error _ -> None in
  let n = List.length reports in
  Printf.eprintf "%s\n\nCompilation failed: %d error%s\n"
    (Common.Diagnostic.render_all ~source reports) n
    (if n = 1 then "" else "s")

(** Create directory if it doesn't exist (including parents) *)
let ensure_dir (path: string) : unit =
  let dir = Filename.dirname path in
  if dir <> "." && dir <> "/" && not (Sys.file_exists dir) then
    ignore (Sys.command (Printf.sprintf "mkdir -p %s" (Filename.quote dir)))

(** Assemble .asm to .o and link with driver to produce executable. The
    assembly goes through the C preprocessor, for the names of C functions. *)
let assemble_and_link ~asm_file ~obj_file ~exe_file : (unit, string) result =
  let as_cmd = Printf.sprintf "gcc -c -x assembler-with-cpp -o %s %s"
    (Filename.quote obj_file) (Filename.quote asm_file) in
  let gcc_cmd = Printf.sprintf "gcc -o %s %s %s" 
    (Filename.quote exe_file) (Filename.quote driver_path) (Filename.quote obj_file) in
  match Sys.command as_cmd with
    0 -> 
      (match Sys.command gcc_cmd with
        0 -> Ok ()
      | n -> Error (Printf.sprintf "gcc failed with exit code %d" n))
  | n -> Error (Printf.sprintf "assembling failed with exit code %d" n)

let print_usage () =
  Printf.eprintf "Usage:\n";
  Printf.eprintf "  %s <src_file>... <asm_file>          -- compile to assembly\n" Sys.argv.(0);
  Printf.eprintf "  %s --link <src_file>... <exe_file>   -- compile, assemble, and link\n" Sys.argv.(0)

let () =
  let (link_mode, args) = match List.tl (Array.to_list Sys.argv) with
      "--link" :: rest -> (true, rest) | args -> (false, args) in
  (* The last argument is the output, those before it are the sources *)
  let (src_files, out_file) = match List.rev args with
      out_file :: (_ :: _ as sources) -> (List.rev sources, out_file)
    | _ -> print_usage (); exit 1 in
  let shown_sources = String.concat " " src_files in
  
  if link_mode then begin
    
    let exe_file = out_file in
    let base_name = Filename.remove_extension exe_file in
    let asm_file = base_name ^ ".asm" in
    let obj_file = base_name ^ ".o" in
    let output_name = Filename.basename base_name in
    
    match compile_sources src_files output_name with
      Error reports ->
        print_failure reports;
        exit 1
    | Ok asm_string ->
        ensure_dir asm_file;
        (try write_file asm_file asm_string
        with Sys_error msg ->
          Printf.eprintf "Error writing %s: %s\n" asm_file msg;
          exit 1);
        Printf.printf "Compiled %s -> %s\n" shown_sources asm_file;
        
        match assemble_and_link ~asm_file ~obj_file ~exe_file with
          Ok () ->
            Printf.printf "Assembled %s -> %s\n" asm_file obj_file;
            Printf.printf "Linked -> %s\n" exe_file
        | Error msg ->
            Printf.eprintf "Link failed: %s\n" msg;
            exit 1
  end
  else begin
    let asm_file = out_file in
    let output_name = Filename.remove_extension (Filename.basename asm_file) in
    
    match compile_sources src_files output_name with
      Ok asm_string ->
        ensure_dir asm_file;
        (try 
          write_file asm_file asm_string;
          Printf.printf "Compiled %s -> %s\n" shown_sources asm_file
        with Sys_error msg ->
          Printf.eprintf "Error writing %s: %s\n" asm_file msg;
          exit 1)
    | Error reports ->
        print_failure reports;
        exit 1
  end
