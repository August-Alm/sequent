(**
  The runner of the test suites. A test takes a program through the whole
  pipeline, as bin/compile.ml does, and evaluates the assembly with the
  Aarch64 abstract machine.
*)

open Common.Identifiers

module Pipe = Sequent.Pipeline
module MPrint = Melcore.Printing
module FPrint = Focused.Printing
module APrint = Axil.Printing
module FTerms = Focused.Terms
module ATerms = Axil.Terms
module ACode = Aarch64.Code

let test_count = ref 0
let pass_count = ref 0

let ( let* ) = Result.bind

(** Branch targets without a label. The abstract machine only notices one
    when it is taken; the linker rejects the program. *)
let undefined_labels (code: ACode.code) : string list =
  let defined =
    List.filter_map (function ACode.LAB l -> Some l | _ -> None) code in
  List.filter_map (function
      ACode.B l | ACode.BEQ l | ACode.BNE l | ACode.BLT l | ACode.BGE l
    | ACode.BPL l | ACode.ADR (_, l)
        when l <> "cleanup" && not (List.mem l defined) -> Some l
    | _ -> None) code

(** The program of the library files, the earlier files and the source, in
    that order. The library files and what is included are read from disk,
    relative to where the suite runs. *)
let to_melcore (libs: string list) (before: string list) (source: string) =
  let files = List.mapi (fun i input ->
    (Printf.sprintf "file %d" (i + 1), input)) (before @ [source]) in
  let read file = match List.assoc_opt file files with
      Some input -> Ok input
    | None ->
        (try Ok (In_channel.with_open_bin file In_channel.input_all)
         with Sys_error msg -> Error msg) in
  Pipe.LangStage.files_to_melcore ~read (libs @ List.map fst files)

let print_header (name: string) (libs: string list) (before: string list)
    (source: string) =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  print_endline "────────────────────────────────────────────────────────────────";
  List.iter (Printf.printf "Library file: %s\n\n") libs;
  List.iter (Printf.printf "Earlier file:\n%s\n\n") before;
  print_endline "Source:";
  Printf.printf "%s\n\n" source

(** A program through all stages: the value that the abstract machine
    computes, what the program wrote, and its files by name, or what went
    wrong on the way. It is run with the arguments, its name first. *)
let run_stages ?(trace=false) ?(print_asm=false) ?arguments
    (libs: string list) (before: string list) (source: string)
    : (int * string * (string * string) list, string) result =
    (* Stage 1: Parse and desugar *)
    let* program = to_melcore libs before source in
    print_endline "1. Parse + Desugar: OK";

    (* Stage 2: Melcore type-check *)
    let* (decs, typed_defs) = Pipe.MelcoreStage.type_check program in
    let typed_defs = Pipe.MelcoreStage.prune typed_defs in
    print_endline "2. Melcore type-check: OK";

    (* Stage 3: Inline small definitions, then normalize *)
    let typed_defs = Pipe.MelcoreStage.inline typed_defs in
    let norm_defs = Pipe.MelcoreStage.normalize typed_defs in
    print_endline "3. Inline + Normalize: OK";
    (* Debug: print normalized Melcore for main *)
    (match Path.find_opt (Path.of_string "main") norm_defs with
      Some main_def ->
        Printf.printf "   Normalized main body: %s\n" (MPrint.typed_term_to_string main_def.Melcore.Terms.body)
    | None -> ());

    (* Stage 4: Encode to Core *)
    let* (types_ctx, core_defs) = Pipe.MelcoreStage.encode decs norm_defs in
    print_endline "4. Encode to Core: OK";
    (* Debug: print Core defs *)
    Path.to_list core_defs |> List.iter (fun (p, (def: Core.Terms.definition)) ->
      Printf.printf "   %s: %s\n" (Path.name p) (Core.Printing.command_to_string def.body)
    );

    (* Stage 5: Core type-check *)
    let* (types_ctx, core_defs) = Pipe.CoreStage.type_check types_ctx core_defs in
    print_endline "5. Core type-check: OK";

    (* Stage 6: Monomorphize *)
    let* mono_result = Pipe.CoreStage.monomorphize types_ctx core_defs in
    print_endline "6. Monomorphize: OK";
    Printf.printf "   Generated %d new declarations, %d definitions\n"
      (List.length mono_result.new_declarations)
      (List.length mono_result.definitions);
    (* Debug: print new declarations *)
    List.iter (fun dec ->
      Printf.printf "   New dec: %s\n" (Core.Printing.dec_to_string dec)
    ) mono_result.new_declarations;
    (* Debug: print mono main term_params *)
    Printf.printf "   Mono main term_params: [%s]\n"
      (String.concat "; " (List.map (fun (v, _ct) -> Ident.name v) mono_result.main.term_params));
    (* Debug: print mono main *)
    Printf.printf "   Mono main: %s\n" (Core.Printing.command_to_string mono_result.main.body);
    (* Debug: print mono definitions *)
    List.iter (fun (def: Core.Terms.definition) ->
      Printf.printf "   Mono %s: %s\n" (Path.name def.path) (Core.Printing.command_to_string def.body)
    ) mono_result.definitions;

    (* Stage 7: Focus *)
    let* (focused_decs, focused_main, focused_defs) =
      Pipe.CoreStage.focus types_ctx mono_result in
    print_endline "7. Focus: OK";

    (* Print focused main *)
    print_endline "\nFocused main (before reduce):";
    Printf.printf "%s\n\n" (FPrint.command_to_string focused_main.body);

    (* Print focused defs for debugging *)
    let def_list = Path.to_list focused_defs in
    if List.length def_list > 0 then begin
      print_endline "Focused definitions (before reduce):";
      List.iter (fun (_, (def: FTerms.definition)) ->
        Printf.printf "  %s:\n%s\n\n" (Path.name def.path) (FPrint.command_to_string def.body)
      ) def_list
    end;

    (* Stage 7b: Reduce - inline single-use continuations *)
    let (reduced_main, reduced_defs) =
      Pipe.FocusedStage.reduce focused_main focused_defs in
    print_endline "7b. Reduce: OK";

    (* Print reduced main *)
    print_endline "\nFocused main (after reduce):";
    Printf.printf "%s\n\n" (FPrint.command_to_string reduced_main.body);

    (* Print reduced defs for debugging *)
    let reduced_def_list = Path.to_list reduced_defs in
    if List.length reduced_def_list > 0 then begin
      print_endline "Focused definitions (after reduce):";
      List.iter (fun (_, (def: FTerms.definition)) ->
        Printf.printf "  %s:\n%s\n\n" (Path.name def.path) (FPrint.command_to_string def.body)
      ) reduced_def_list
    end;

    let* _ = Pipe.FocusedStage.type_check focused_decs reduced_main reduced_defs in
    print_endline "8. Focused type-check: OK";

    (* Stage 9: Linearize to Axil *)
    let* (axil_decs, axil_main, axil_defs) =
      Pipe.AxilStage.linearize focused_decs reduced_main reduced_defs in
    print_endline "9. Linearize to Axil: OK";

    (* Print axil main *)
    print_endline "\nAxil main:";
    Printf.printf "%s\n\n" (APrint.command_to_string axil_main.body);

    (* Print axil defs for debugging *)
    let axil_def_list = Path.to_list axil_defs in
    if List.length axil_def_list > 0 then begin
      print_endline "Axil definitions:";
      List.iter (fun (_, (def: ATerms.definition)) ->
        Printf.printf "  %s:\n%s\n\n" (Path.name def.path) (APrint.command_to_string def.body)
      ) axil_def_list
    end;

    let* _ = Pipe.AxilStage.type_check axil_decs axil_main axil_defs in
    print_endline "10. Axil type-check: OK";

    (* Stage 11: Compile to Aarch64 *)
    let* (asm_code, _arg_count) =
      Pipe.EmitStage.compile Pipe.EmitStage.AARCH64 axil_main axil_defs in
    print_endline "11. Compile to Aarch64: OK";
    let* () = match undefined_labels asm_code with
        [] -> Ok ()
      | labels -> Error ("undefined labels: " ^ String.concat ", " labels)
    in

    (* Print generated Aarch64 code *)
    if print_asm then begin
      print_endline "\nAarch64 code:";
      Printf.printf "%s\n\n" (ACode.Code.emit_all asm_code)
    end;

    (* Stage 12: Evaluate using Aarch64 semantics *)
    let* result =
      Pipe.EmitStage.eval ~trace ~max_steps:50000 ?arguments asm_code in
    print_endline "12. Aarch64 eval: OK";

    Ok result

(** With output, the program must also have written exactly that; with
    files, it must have left exactly those, each with its name and what it
    holds *)
let run_test ?(trace=false) ?(print_asm=false) ?(libs=[]) ?(before=[]) ?output
    ?files ?arguments ~name ~expected (source: string) =
  print_header name libs before source;
  let result =
    run_stages ~trace ~print_asm ?arguments libs before source in

  print_newline ();
  (match result with
    Ok (actual, written, left) ->
      Printf.printf "Result: %d\n" actual;
      if written <> "" then Printf.printf "Output: %S\n" written;
      List.iter (fun (file, holds) ->
        Printf.printf "File %S: %S\n" file holds) left;
      if actual <> expected then
        Printf.printf "FAIL ✗ (expected %d, got %d)\n" expected actual
      else (match output, files with
        Some wanted, _ when wanted <> written ->
          Printf.printf "FAIL ✗ (expected the output %S)\n" wanted
      | _, Some wanted when List.sort compare wanted <> left ->
          Printf.printf "FAIL ✗ (expected the files %s)\n"
            (String.concat ", " (List.map (fun (file, holds) ->
              Printf.sprintf "%S: %S" file holds) wanted))
      | _ ->
          Printf.printf "PASS ✓ (expected %d)\n" expected;
          incr pass_count)

  | Error msg -> Printf.printf "FAIL ✗: %s\n" msg);
  print_newline ()

let contains (s: string) (sub: string) : bool =
  let n = String.length sub in
  let rec go i =
    i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(** The source must be rejected, at the latest by the Axil type-check,
    with an error message that contains [expected]. *)
let run_reject_test ?(libs=[]) ?(before=[]) ~name ~expected (source: string) =
  print_header name libs before source;
  let result =
    let* program = to_melcore libs before source in
    let* (decs, typed_defs) = Pipe.MelcoreStage.type_check program in
    let typed_defs = Pipe.MelcoreStage.prune typed_defs in
    let typed_defs = Pipe.MelcoreStage.inline typed_defs in
    let norm_defs = Pipe.MelcoreStage.normalize typed_defs in
    let* (types_ctx, core_defs) = Pipe.MelcoreStage.encode decs norm_defs in
    let* (types_ctx, core_defs) = Pipe.CoreStage.type_check types_ctx core_defs in
    let* mono_result = Pipe.CoreStage.monomorphize types_ctx core_defs in
    let* (focused_decs, focused_main, focused_defs) =
      Pipe.CoreStage.focus types_ctx mono_result in
    let (reduced_main, reduced_defs) =
      Pipe.FocusedStage.reduce focused_main focused_defs in
    let* _ = Pipe.FocusedStage.type_check focused_decs reduced_main reduced_defs in
    let* (axil_decs, axil_main, axil_defs) =
      Pipe.AxilStage.linearize focused_decs reduced_main reduced_defs in
    let* _ = Pipe.AxilStage.type_check axil_decs axil_main axil_defs in
    Ok ()
  in
  (match result with
    Error msg when contains msg expected ->
      Printf.printf "PASS ✓ (rejected: %s)\n" msg;
      incr pass_count
  | Error msg ->
      Printf.printf "FAIL ✗ (expected an error containing \"%s\"): %s\n" expected msg
  | Ok () ->
      Printf.printf "FAIL ✗ (accepted, expected an error containing \"%s\")\n" expected);
  print_newline ()

(** The source must pass every stage, and the abstract machine must then
    stop with a message that contains [expected]. *)
let run_fail_test ?(libs=[]) ?(before=[]) ?arguments ~name ~expected
    (source: string) =
  print_header name libs before source;
  let result = run_stages ?arguments libs before source in
  print_newline ();
  (match result with
    Error msg when contains msg "Assembly evaluation error"
        && contains msg expected ->
      Printf.printf "PASS ✓ (stopped: %s)\n" msg;
      incr pass_count
  | Error msg ->
      Printf.printf "FAIL ✗ (expected the run to stop with \"%s\"): %s\n" expected msg
  | Ok (actual, _, _) ->
      Printf.printf "FAIL ✗ (result %d, expected the run to stop with \"%s\")\n"
        actual expected);
  print_newline ()

let print_summary () =
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Results: %d/%d tests passed\n" !pass_count !test_count;
  print_endline "════════════════════════════════════════════════════════════════"
