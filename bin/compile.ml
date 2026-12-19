(**
  Compiler executable for the Sequent language.
  
  Usage: 
    compile <src_file>... <asm_file>           -- compile to assembly only
    compile --link <src_file>... <exe_file>    -- compile, assemble, and link
    compile --check <src_file>...              -- only report what is wrong

  With --json before the files, what is wrong is printed as a JSON list on
  the standard output, for tools.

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

let read (file: string) : (string, string) result =
  try Ok (read_file file) with Sys_error msg -> Error msg

let compile_sources (files: string list) (output_name: string)
    : string Pipe.checked =
  let* program = Pipe.LangStage.files_to_melcore ~read files in
  let* checked = Pipe.MelcoreStage.type_check program in
  let* (axil_decs, axil_main, axil_defs) = Pipe.lower checked in
  Pipe.EmitStage.compile_to_string Pipe.EmitStage.AARCH64 output_name
    axil_decs axil_main axil_defs

let write_file (path: string) (content: string) : unit =
  let oc = open_out path in
  output_string oc content;
  close_out oc

(** What is wrong with the program: each report with the lines of the
    source that it is about, and how many there are; or all of them as one
    JSON list *)
let print_failure ?(what = "Compilation") ~(json: bool)
    (reports: Common.Diagnostic.t list) : unit =
  let source file = try Some (read_file file) with Sys_error _ -> None in
  if json then
    print_endline (Common.Json.to_string (Common.Json.List
      (List.map (Common.Diagnostic.to_json ~source) reports)))
  else
    let n = List.length reports in
    Printf.eprintf "%s\n\n%s failed: %d error%s\n"
      (Common.Diagnostic.render_all ~source reports) what n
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
  let gcc_cmd = Printf.sprintf "gcc -pthread -o %s %s %s" 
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
  Printf.eprintf "  %s --link <src_file>... <exe_file>   -- compile, assemble, and link\n" Sys.argv.(0);
  Printf.eprintf "  %s --check <src_file>...             -- only report what is wrong\n" Sys.argv.(0);
  Printf.eprintf "With --json, what is wrong is printed as a JSON list.\n"

let () =
  let rec options (link, check, json) = function
      "--link" :: rest -> options (true, check, json) rest
    | "--check" :: rest -> options (link, true, json) rest
    | "--json" :: rest -> options (link, check, true) rest
    | args -> ((link, check, json), args) in
  let ((link_mode, check_mode, json), args) =
    options (false, false, false) (List.tl (Array.to_list Sys.argv)) in
  if check_mode then begin
    if args = [] then (print_usage (); exit 1);
    match Pipe.Check.whole ~read args with
      [] ->
        if json then print_endline "[]"
        else Printf.printf "Checked %s\n" (String.concat " " args);
        exit 0
    | reports ->
        print_failure ~what:"Check" ~json reports;
        exit 1
  end;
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
        print_failure ~json reports;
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
        print_failure ~json reports;
        exit 1
  end
