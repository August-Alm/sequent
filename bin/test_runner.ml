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
module Diagnostic = Common.Diagnostic
module Json = Common.Json

let test_count = ref 0
let pass_count = ref 0

let ( let* ) = Result.bind

(** Branch targets without a label. The abstract machine only notices one
    when it is taken; the linker rejects the program. The routine around
    the code has the two where it is left. *)
let undefined_labels (code: ACode.code) : string list =
  let defined =
    List.filter_map (function ACode.LAB l -> Some l | _ -> None) code in
  List.filter_map (function
      ACode.B l | ACode.BEQ l | ACode.BNE l | ACode.BLT l | ACode.BGE l
    | ACode.BPL l | ACode.ADR (_, l)
        when l <> "cleanup" && l <> "thread_end"
             && not (List.mem l defined) -> Some l
    | _ -> None) code

(** The files of a test, in their order, and what reads one: the library
    files, the earlier files and the source. The library files and what is
    included are read from disk, relative to where the suite runs. *)
let sources (libs: string list) (before: string list) (source: string)
    : string list * (string -> (string, string) result) =
  let files = List.mapi (fun i input ->
    (Printf.sprintf "file %d" (i + 1), input)) (before @ [source]) in
  let read file = match List.assoc_opt file files with
      Some input -> Ok input
    | None ->
        (try Ok (In_channel.with_open_bin file In_channel.input_all)
         with Sys_error msg -> Error msg) in
  (libs @ List.map fst files, read)

(** The program of those files *)
let to_melcore (libs: string list) (before: string list) (source: string) =
  let (files, read) = sources libs before source in
  Pipe.LangStage.files_to_melcore ~read files

(** The reports as the compiler prints them, with the lines of the files of
    the test *)
let render (libs: string list) (before: string list) (source: string)
    (reports: Diagnostic.t list) : string =
  let (_, read) = sources libs before source in
  Diagnostic.render_all ~source:(fun file -> Result.to_option (read file))
    reports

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

(** A program through all stages: what the compiler reports if it rejects
    the program; else the value that the abstract machine computes, what
    the program wrote, and its files by name, or how the run stopped. It is
    run with the arguments, its name first. *)
let run_stages ?(trace=false) ?(print_asm=false) ?arguments
    (libs: string list) (before: string list) (source: string)
    : (int * string * (string * string) list, string) result Pipe.checked =
    (* Stage 1: Parse and desugar *)
    let* program = to_melcore libs before source in
    print_endline "1. Parse + Desugar: OK";

    (* Stage 2: Melcore type-check *)
    let* (decs, typed_defs) = Pipe.MelcoreStage.type_check program in
    let origins = Pipe.Origins.of_definitions typed_defs in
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
    let* (types_ctx, core_defs) =
      Pipe.MelcoreStage.encode ~origins decs norm_defs in
    print_endline "4. Encode to Core: OK";
    (* Debug: print Core defs *)
    Path.to_list core_defs |> List.iter (fun (p, (def: Core.Terms.definition)) ->
      Printf.printf "   %s: %s\n" (Path.name p) (Core.Printing.command_to_string def.body)
    );

    (* Stage 5: Core type-check *)
    let* (types_ctx, core_defs) =
      Pipe.CoreStage.type_check ~origins types_ctx core_defs in
    print_endline "5. Core type-check: OK";

    (* Stage 6: Monomorphize *)
    let* mono_result =
      Pipe.CoreStage.monomorphize ~origins types_ctx core_defs in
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
      Pipe.CoreStage.focus ~origins types_ctx mono_result in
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

    let* _ = Pipe.FocusedStage.type_check ~origins focused_decs reduced_main
      reduced_defs in
    print_endline "8. Focused type-check: OK";

    (* Stage 9: Linearize to Axil *)
    let* (axil_decs, axil_main, axil_defs) =
      Pipe.AxilStage.linearize ~origins focused_decs reduced_main reduced_defs in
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

    let* _ =
      Pipe.AxilStage.type_check ~origins axil_decs axil_main axil_defs in
    print_endline "10. Axil type-check: OK";

    (* Stage 11: Compile to Aarch64. With SEQ_THREADED set, every program
      has its blocks as one with threads. *)
    let threaded = Sys.getenv_opt "SEQ_THREADED" <> None in
    let* (asm_code, _arg_count) =
      Pipe.EmitStage.compile ~threaded Pipe.EmitStage.AARCH64 axil_decs
        axil_main axil_defs in
    print_endline "11. Compile to Aarch64: OK";
    let* () = match undefined_labels asm_code with
        [] -> Ok ()
      | labels ->
          Error [Diagnostic.internal ~stage:"Emit"
            ("undefined labels: " ^ String.concat ", " labels)]
    in
    (* Right code, but no test should lose the late moves unnoticed *)
    let* () = match !Sequent.Compile_aarch64.given_up with
        0 -> Ok ()
      | n ->
          Error [Diagnostic.internal ~stage:"Emit"
            (Printf.sprintf "moves are not made late in %d definitions" n)]
    in

    (* Print generated Aarch64 code *)
    if print_asm then begin
      print_endline "\nAarch64 code:";
      Printf.printf "%s\n\n" (ACode.Code.emit_all asm_code)
    end;

    (* Stage 12: Evaluate using Aarch64 semantics. With fewer registers
      for values (SEQ_PLACES) a program takes more steps. *)
    let max_steps =
      if Sys.getenv_opt "SEQ_PLACES" = None then 50000 else 500000 in
    let result =
      Pipe.EmitStage.eval ~trace ~max_steps ?arguments asm_code in
    if Result.is_ok result then print_endline "12. Aarch64 eval: OK";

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
    Ok (Ok (actual, written, left)) ->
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

  | Ok (Error msg) -> Printf.printf "FAIL ✗: %s\n" msg
  | Error reports ->
      Printf.printf "FAIL ✗:\n%s\n" (render libs before source reports));
  print_newline ()

let contains (s: string) (sub: string) : bool =
  let n = String.length sub in
  let rec go i =
    i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(** The source must be rejected, at the latest by the Axil type-check. The
    first report has the code; the reports after it, if any, have the codes
    of [more]. With [line], the first report is at that line of the source.
    What the compiler prints contains each text of [shows] and none of
    [lacks]: that is for the tests of the reports themselves. *)
let run_reject_test ?(libs=[]) ?(before=[]) ?line ?(more=[]) ?(shows=[])
    ?(lacks=[]) ~name ~code (source: string) =
  print_header name libs before source;
  let result =
    let* program = to_melcore libs before source in
    let* checked = Pipe.MelcoreStage.type_check program in
    let* _ = Pipe.lower checked in
    Ok ()
  in
  let file = Printf.sprintf "file %d" (List.length before + 1) in
  (match result with
    Error reports ->
      let printed = render libs before source reports in
      let codes = List.map (fun (d: Diagnostic.t) -> d.code) reports in
      let at_line = match line, reports with
          None, _ -> true
        | Some n, { span = Some span; _ } :: _ ->
            span.file = file && span.first.line = n
        | Some _, _ -> false in
      let missing = List.filter (fun text -> not (contains printed text)) shows in
      let unwanted = List.filter (contains printed) lacks in
      if codes <> code :: more then
        Printf.printf "FAIL ✗ (expected the errors %s):\n%s\n"
          (String.concat ", " (code :: more)) printed
      else if not at_line then
        Printf.printf "FAIL ✗ (expected the error at line %d):\n%s\n"
          (Option.get line) printed
      else if missing <> [] then
        Printf.printf "FAIL ✗ (expected the report to show \"%s\"):\n%s\n"
          (List.hd missing) printed
      else if unwanted <> [] then
        Printf.printf "FAIL ✗ (expected the report not to show \"%s\"):\n%s\n"
          (List.hd unwanted) printed
      else begin
        Printf.printf "PASS ✓ (rejected)\n%s\n" printed;
        incr pass_count
      end
  | Ok () ->
      Printf.printf "FAIL ✗ (accepted, expected the error %s)\n" code);
  print_newline ()

(** The source must pass every stage, and the abstract machine must then
    stop with a message that contains [expected]. *)
let run_fail_test ?(libs=[]) ?(before=[]) ?arguments ~name ~expected
    (source: string) =
  print_header name libs before source;
  let result = run_stages ?arguments libs before source in
  print_newline ();
  (match result with
    Ok (Error msg) when contains msg "Assembly evaluation error"
        && contains msg expected ->
      Printf.printf "PASS ✓ (stopped: %s)\n" msg;
      incr pass_count
  | Ok (Error msg) ->
      Printf.printf "FAIL ✗ (expected the run to stop with \"%s\"): %s\n" expected msg
  | Error reports ->
      Printf.printf "FAIL ✗ (expected the run to stop with \"%s\"):\n%s\n"
        expected (render libs before source reports)
  | Ok (Ok (actual, _, _)) ->
      Printf.printf "FAIL ✗ (result %d, expected the run to stop with \"%s\")\n"
        actual expected);
  print_newline ()

(** What a stage raises that is no report is a fault of the compiler: it is
    reported as one, with the stage and the definition it was working on.
    For a definition that a stage derived, that is the one of the source. *)
let run_fault_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let result = Pipe.stage "Focus" (fun () ->
    Pipe.for_definition "Focus" (Path.of_string "f") (fun () ->
      failwith "no such case")) in
  let outside = Pipe.stage "Emit" (fun () -> failwith "no such case") in
  let at: Diagnostic.span =
    { file = "f.mc"; first = { line = 3; column = 5 }
    ; last = { line = 3; column = 6 } } in
  let f = Path.of_string "f" in
  let origins = Path.of_list [(f,
    { Melcore.Terms.shown = "M.f"; name_at = at; params_at = []
    ; result_at = at })] in
  let derived = Pipe.stage "Focus" (fun () ->
    Pipe.for_definition ~origins "Focus" (Path.access f "inst_0") (fun () ->
      failwith "no such case")) in
  let unchecked = Pipe.check_all ~origins "Core check"
    (fun () -> Error "ill-typed") Fun.id [(Path.access f "inst_0", ())] in
  let at_source = List.for_all (function
      Error [report] ->
        let printed = Diagnostic.render report in
        contains printed "\n --> f.mc:3:5, in M.f\n"
        && contains printed "= note: while compiling it as f.inst_0\n"
    | _ -> false) [derived; Result.map ignore unchecked] in
  (match result, outside with
    Error [({ blame = Compiler; code = "E0900"; definition = Some "f"; _ }
            as report)],
    Error [{ blame = Compiler; code = "E0900"; definition = None; _ }]
      when at_source && contains (Diagnostic.render report)
        "internal error[E0900]: Focus: Failure(\"no such case\")\n --> in f" ->
      Printf.printf "PASS ✓\n%s\n" (Diagnostic.render report);
      incr pass_count
  | Error reports, _ ->
      Printf.printf "FAIL ✗:\n%s\n" (Diagnostic.render_all reports)
  | Ok (), _ -> Printf.printf "FAIL ✗ (no report)\n");
  print_newline ()

(** The Axil check has continuations linear: a substitute neither copies
    nor drops one, and only a continuation holds one; what holds a linear
    value is linear. The code generator never tests the count of what is
    linear, and takes the same judgement for a declaration. No source
    gives such terms, so they are written in Axil here. *)
let run_continuation_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open Axil.Types.AxilBase in
  let open Axil.Types.AxilTypes in
  let int = Ext Common.External.Int in
  let k = Ident.mk "k" and x = Ident.mk "x" and f = Ident.mk "f" in
  let r = Ident.mk "r" in
  let k1 = Ident.mk "k1" and k2 = Ident.mk "k2" in
  let dec name data_sort usage xtors: dec =
    { name; data_sort; usage; param_kinds = []; type_args = []; xtors } in
  (* A type of data with one constructor, of one field *)
  let data name usage (field: chiral_typ): dec * xtor =
    let path = Path.of_string name in
    let xtor: xtor =
      { name = Path.of_string (name ^ "_mk"); quantified = []
      ; existentials = []; argument_types = [field]; main = Sgn (path, [])
      ; original_index = 0 } in
    (dec path Common.Types.Data usage [xtor], xtor) in
  let unr = Common.Uses.Unr and lin = Common.Uses.Lin in
  let obj = dec (Path.of_string "obj") Common.Types.Codata unr [] in
  let lin_obj = dec (Path.of_string "lin_obj") Common.Types.Codata lin [] in
  let res = dec (Path.of_string "res") Common.Types.Data lin [] in
  let res_typ = Prd (Sgn (res.name, [])) in
  let (box, hold) = data "box" unr (Cns int) in
  let (lin_box, lin_hold) = data "lin_box" lin (Cns int) in
  let (wrap, wrap_mk) = data "wrap" unr res_typ in
  let (lin_wrap, lin_wrap_mk) = data "lin_wrap" lin res_typ in
  let decs = Path.of_list (List.map (fun (d: dec) -> (d.name, d))
    [obj; lin_obj; res; box; lin_box; wrap; lin_wrap]) in
  (* The definition has the binding and then an int *)
  let check (held: Ident.t * chiral_typ) (body: ATerms.command) =
    let def: ATerms.definition =
      { path = Path.of_string "d"; term_params = [held; (x, Prd int)]; body } in
    let defs = Path.of_list [(def.path, def)] in
    ATerms.check_def (ATerms.make_tc_context decs defs) def in
  let cont = (k, Cns int) and value = (r, res_typ) in
  let closure (v, _) dec branches: ATerms.command =
    ATerms.New { v = f; dec; captured_ctx = [v]; remaining_ctx = [x]; branches
               ; body = ATerms.End } in
  let built (v, _) dec (xtor: xtor): ATerms.command =
    ATerms.Let { v = f; dec; xtor = xtor.name; captured_ctx = [v]
               ; remaining_ctx = [x]; body = ATerms.End } in
  let accepted = function Ok _ -> true | Error _ -> false in
  let used (uses: Common.Uses.use) = function
      Error (ATerms.UsageViolation { var; declared = Common.Uses.Lin; uses = u }) ->
        Ident.equal var k && u = uses
    | _ -> false in
  let continuation_held = function
      Error (ATerms.ContinuationHeld { var; by }) ->
        Ident.equal var k && Ident.equal by f
    | _ -> false in
  let linear_held = function
      Error (ATerms.LinearHeld { var; by }) ->
        Ident.equal var r && Ident.equal by f
    | _ -> false in
  let cases =
    [ "a continuation copied",
      check cont (ATerms.Substitute ([(k1, k); (k2, k); (x, x)], ATerms.End)),
      used unr
    ; "a continuation dropped",
      check cont (ATerms.Substitute ([(x, x)], ATerms.End)), used Common.Uses.Era
    ; "a continuation passed on once",
      check cont (ATerms.Substitute ([(x, x); (k, k)], ATerms.End)), accepted
    ; "a continuation held by an object",
      check cont (closure cont obj []), continuation_held
    ; "a continuation held by a linear object",
      check cont (closure cont lin_obj []), continuation_held
    ; "a continuation held by a value",
      check cont (built cont box hold), continuation_held
    ; "a continuation held by a linear value",
      check cont (built cont lin_box lin_hold), continuation_held
    ; "a continuation held by a continuation",
      check cont (closure cont box [(hold.name, [], [k1], ATerms.End)]),
      accepted
    ; "a linear value held by an object",
      check value (closure value obj []), linear_held
    ; "a linear value held by a linear object",
      check value (closure value lin_obj []), accepted
    ; "a linear value held by a value",
      check value (built value wrap wrap_mk), linear_held
    ; "a linear value held by a linear value",
      check value (built value lin_wrap lin_wrap_mk), accepted
    ; "a linear value held by a continuation",
      check value (closure value box [(hold.name, [], [k1], ATerms.End)]),
      accepted
    ] in
  List.iter (fun (what, result, _) ->
    Printf.printf "%s: %s\n" what
      (match result with
        Ok _ -> "accepted"
      | Error e -> APrint.check_error_to_string e)) cases;
  (* What the code generator takes as never shared, and as that whatever
    the type arguments are *)
  let pair_of (arg: dec): dec =
    { (dec (Path.of_string "pair") Common.Types.Data unr []) with
      type_args = [Sgn (arg.name, [])] } in
  let judged (d: dec) ~producer =
    (ATerms.dec_linear decs d ~producer,
     ATerms.dec_linear ~always:true decs d ~producer) in
  let judgements =
    [ "a continuation", judged box ~producer:false, (true, true)
    ; "a call that waits", judged obj ~producer:true, (true, true)
    ; "an object", judged obj ~producer:false, (false, false)
    ; "a linear object", judged lin_obj ~producer:false, (true, true)
    ; "a value", judged box ~producer:true, (false, false)
    ; "a linear value", judged lin_box ~producer:true, (true, true)
    ; "a pair of a linear value", judged (pair_of res) ~producer:true,
      (true, false)
    ; "a pair of a value", judged (pair_of box) ~producer:true, (false, false)
    ] in
  List.iter (fun (what, (linear, always), _) ->
    Printf.printf "%s: %s\n" what
      (if always then "linear" else if linear then "linear by its arguments"
       else "may be shared")) judgements;
  let wrong =
    List.filter_map (fun (what, result, expected) ->
      if expected result then None else Some what) cases @
    List.filter_map (fun (what, got, expected) ->
      if got = expected then None else Some what) judgements in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** The places for values have no end: registers first, then words. No
    two places are one, and none is a register that something else has:
    a list of blocks, a scratch register, the one of a held block, sp,
    X18. A float has a register only while the second place of its value
    is one, and else a word that is no place and no other float's. *)
let run_places_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let module R = ACode.Register in
  let many = List.init 200 Fun.id in
  let places = List.map R.location many in
  let (s1, s2) = R.scratch in
  let taken =
    [R.heap; R.free; R.closures; R.temp; R.held; R.sp; s1; s2; R.mk 18] in
  let float_right pos =
    let second = R.location (2 * pos + 1) in
    let d = R.float_location pos in
    if R.is_slot second then
      R.is_slot d && not (List.exists (R.equal d) places)
      && R.slot d = R.slot second + (if R.slot second mod 3 = 0 then 2 else 1)
    else R.to_int d = 16 + pos && R.to_int d < R.to_int R.float_temp in
  let floats = List.init 100 R.float_location in
  let wrong = List.filter_map (fun (what, holds) ->
    if holds then None else Some what)
    [ "two places are one",
      List.length (List.sort_uniq compare (List.map R.to_int places)) = 200
    ; "a place is a register that is taken",
      not (List.exists (fun p -> List.exists (R.equal p) taken) places)
    ; "the registers come first, then the words in their order",
      List.for_all (fun n ->
        let p = R.location n in
        if n < R.places then not (R.is_slot p) && R.to_int p < R.to_int R.sp
        else
          let k = n - R.places in
          R.is_slot p && R.slot p = k + k / 2) many
    ; "a value can be in each register for values and in no other",
      List.length R.for_values = R.places + 1
      && List.for_all (fun r ->
           R.equal r R.held
           || List.exists (R.equal r) (List.filteri (fun n _ ->
                n < R.places) places)) R.for_values
    ; "the place of a float", List.for_all float_right (List.init 100 Fun.id)
    ; "two floats in one place",
      List.length (List.sort_uniq compare (List.map R.to_int floats)) = 100
    ] in
  Printf.printf "%d places are registers, the last one %s; held: %s\n"
    R.places
    (if R.places = 0 then "none"
     else R.to_string (R.location (R.places - 1)))
    (R.to_string R.held);
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** A place that is a word is read into a scratch register before the
    instruction and written from one after it: each piece of code and
    what Slots makes of it *)
let run_slots_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open ACode in
  let x = Register.mk and w = Register.of_slot in
  let sp = Register.sp in
  let (s1, s2) = Register.scratch in
  let (f1, _) = Register.float_scratch in
  let call = CALL ("f", [X (w 0); D (w 1)], X (w 2), [X (w 3); X (x 4)]) in
  let cases =
    [ "registers alone are left as they are",
      [ADD (x 3, x 4, x 5); FADD (x 16, x 17, x 18)],
      [ADD (x 3, x 4, x 5); FADD (x 16, x 17, x 18)]
    ; "a move into a word is a store",
      [MOVR (w 0, x 3)], [STR (x 3, sp, 0)]
    ; "a move out of a word is a load",
      [MOVR (x 3, w 1)], [LDR (x 3, sp, 8)]
    ; "a move between two words goes through a scratch register",
      [MOVR (w 2, w 0)], [LDR (s1, sp, 0); STR (s1, sp, 16)]
    ; "a move of a word to itself is none", [MOVR (w 2, w 2)], []
    ; "what is read is loaded, what is written is stored",
      [ADD (w 0, w 1, x 4)],
      [LDR (s1, sp, 8); ADD (s1, s1, x 4); STR (s1, sp, 0)]
    ; "two words that are read have a scratch register each",
      [STR (w 0, w 1, 24)],
      [LDR (s1, sp, 0); LDR (s2, sp, 8); STR (s1, s2, 24)]
    ; "a word that is read twice is loaded once",
      [CMPR (w 3, w 3)], [LDR (s1, sp, 24); CMPR (s1, s1)]
    ; "a word that is read and written",
      [ADDI (w 1, w 1, 7)],
      [LDR (s1, sp, 8); ADDI (s1, s1, 7); STR (s1, sp, 8)]
    ; "the flags of a comparison reach the branch",
      [CMPI (w 0, 5); CSETEQ (w 1); BEQ "l"],
      [LDR (s1, sp, 0); CMPI (s1, 5); CSETEQ s1; STR (s1, sp, 8); BEQ "l"]
    ; "a jump to the address in a word",
      [BR (w 0)], [LDR (s1, sp, 0); BR s1]
    ; "a constant and an address into a word",
      [MOVI (w 0, 9L); ADR (w 1, "l")],
      [MOVI (s1, 9L); STR (s1, sp, 0); ADR (s1, "l"); STR (s1, sp, 8)]
    ; "a remainder of three words is made in two steps",
      [MSUB (w 0, w 1, w 2, w 3)],
      [ LDR (s1, sp, 8); LDR (s2, sp, 16); MUL (s1, s1, s2)
      ; LDR (s2, sp, 24); SUB (s1, s2, s1); STR (s1, sp, 0) ]
    ; "a remainder of two words is one instruction",
      [MSUB (x 3, x 2, w 1, w 0)],
      [LDR (s1, sp, 0); LDR (s2, sp, 8); MSUB (x 3, x 2, s2, s1)]
    ; "a float in a word",
      [FADD (w 0, w 1, x 17); FMOVR (x 16, w 2); FMOVR (w 2, w 0)],
      [ LDRD (f1, sp, 8); FADD (f1, f1, x 17); STRD (f1, sp, 0)
      ; LDRD (x 16, sp, 16); LDRD (f1, sp, 0); STRD (f1, sp, 16) ]
    ; "a float from an address that is in a word",
      [LDRD (w 0, w 1, 24); FCVTZS (w 2, w 0)],
      [ LDR (s1, sp, 8); LDRD (f1, s1, 24); STRD (f1, sp, 0)
      ; LDRD (f1, sp, 0); FCVTZS (s1, f1); STR (s1, sp, 16) ]
    ; "a call of C keeps its places", [call], [call]
    ] in
  let show code =
    String.concat "; " (List.map (fun i ->
      match i with
        CALL (f, _, _, _) -> "CALL " ^ f
      | i -> String.trim (Code.emit i)) code) in
  let wrong = List.filter_map (fun (what, code, expected) ->
    let got = Aarch64.Slots.run code in
    Printf.printf "%s:\n  %s\n  => %s\n" what (show code) (show got);
    if got = expected then None else Some what) cases in
  (* The words that the entries of the program make room for *)
  let words = Code.slot_words (List.concat_map (fun (_, _, code) -> code) cases) in
  Printf.printf "words: %d\n" words;
  let wrong = wrong @ (if words = 4 then [] else ["the number of words"]) in
  (* A word that no instruction reaches from sp is refused *)
  let refused code =
    match Aarch64.Slots.run code with
      exception Aarch64.Slots.Too_many _ -> true
    | _ -> false in
  let wrong = wrong @ List.filter_map (fun (what, holds) ->
    if holds then None else Some what)
    [ "the last word in reach", not (refused [MOVR (x 3, w 3999)])
    ; "a word out of reach", refused [MOVR (x 3, w 4000)]
    ; "a float out of reach", refused [FADD (x 16, x 17, w 4001)]
    ; "a word out of reach in a call",
      refused [CALL ("f", [X (x 3)], D (w 4000), [])]
    ] in
  (* The machine does not run what follows as text: a call of C, where
    two pushes are below the words, and the entries of the program,
    which make room for three words as 32 bytes *)
  let call =
    Code.emit (CALL ("f", [X (w 0); D (w 1); X (x 5)], X (w 2),
      [X (x 5); X (w 3); D (x 16)])) in
  let call_expected = String.concat "\n"
    [ "STP X5, X5, [sp, -16]!"; "STP D16, D16, [sp, -16]!"
    ; "MOV X1, X5"; "LDR X0, [sp, 32]"; "LDR D0, [sp, 40]"
    ; "BL C(f)"; "STR X0, [sp, 48]"
    ; "LDP D16, D31, [sp], 16"; "LDP X5, X2, [sp], 16" ] in
  Printf.printf "a call of C with words:\n%s\n" call;
  let routine =
    Code.into_aarch64_routine "t"
      (Aarch64.Slots.run [MOVR (w 2, x 3)] @ [LAB "thread"]) 0 in
  let wrong = wrong @ List.filter_map (fun (what, holds) ->
    if holds then None else Some what)
    [ "the text of a call of C", call = call_expected
    ; "the room that the entries make",
      List.length (String.split_on_char '\n' routine
        |> List.filter (( = ) "SUB sp, sp, 32")) = 2
    ; "the room given back",
      contains routine "\nADD sp, sp, 32\n"
      && contains routine "\nLDR X2, [sp, 32]\n"
      && contains routine "\nADD sp, sp, 48\n"
    ] in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** Moves made late: each piece of code and what becomes of it. A marker
    says which registers hold a value; "entry" is entered from elsewhere,
    "out" is not in the code. *)
let run_late_moves_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open ACode in
  let x = Register.mk in
  let move d s = MOVR (x d, x s) in
  let swap a b = [move 2 a; move a b; move b 2] in
  let cases =
    [ "a chain of moves is one move",
      [move 4 3; move 5 4; LIVE [x 5]; B "out"],
      Some [move 5 3; B "out"]
    ; "a move of a register to itself is none",
      [move 4 4; LIVE [x 4]; B "out"],
      Some [B "out"]
    ; "a value is read where it is",
      [move 4 3; STR (x 4, x 6, 16); LIVE []; B "out"],
      Some [STR (x 3, x 6, 16); B "out"]
    ; "a swap and the same swap again are nothing",
      swap 3 4 @ swap 3 4 @ [LIVE [x 3; x 4]; B "out"],
      Some [B "out"]
    ; "a swap goes through a register that is free",
      swap 3 4 @ [LIVE [x 3; x 4]; B "out"],
      Some [move 5 3; move 3 4; move 4 5; B "out"]
    ; "a copy is made when the register is written",
      [move 4 3; ADDI (x 3, x 3, 1); LIVE [x 3; x 4]; B "out"],
      Some [move 4 3; ADDI (x 3, x 3, 1); B "out"]
    ; "a path aside and back finds the values where they are",
      [ move 4 3; LIVE [x 4]; CMPI (x 4, 0); BEQ "side"; ADDI (x 4, x 4, 1)
      ; LAB "back"; LIVE [x 4]; B "out"
      ; LAB "side"; ADDI (x 4, x 4, 2); B "back" ],
      Some
        [ CMPI (x 3, 0); BEQ "side"; ADDI (x 3, x 3, 1)
        ; LAB "back"; move 4 3; B "out"
        ; LAB "side"; ADDI (x 3, x 3, 2); B "back" ]
    ; "a path aside puts a value back before it joins",
      [ LIVE [x 4]; CMPI (x 4, 0); BEQ "side"
      ; LAB "back"; LIVE [x 4]; B "out"
      ; LAB "side"; move 6 4; ADDI (x 6, x 6, 2); move 4 6; B "back" ],
      Some
        [ CMPI (x 4, 0); BEQ "side"
        ; LAB "back"; B "out"
        ; LAB "side"; ADDI (x 6, x 4, 2); move 4 6; B "back" ]
    ; "a jump by register reads the address where it is",
      [move 2 6; LIVE [x 2; x 4]; BR (x 2)],
      Some [BR (x 6)]
    ; "a label entered from elsewhere has the values at home",
      [move 4 3; LIVE [x 4]; LAB "entry"; B "out"],
      Some [move 4 3; LAB "entry"; B "out"]
    ; "a call of C has them at home too",
      [ move 4 3; LIVE [x 4]
      ; CALL ("f", [X (x 4)], X (x 5), [X (x 4)]); LIVE [x 5]; B "out" ],
      Some [move 4 3; CALL ("f", [X (x 4)], X (x 5), [X (x 4)]); B "out"]
    ; "the list of blocks stays in its register",
      [move 4 0; MOVR (x 0, x 5); LIVE [x 4]; B "out"],
      Some [move 4 0; MOVR (x 0, x 5); B "out"]
    ; "with every register in use a swap cannot be made late",
      swap 3 4 @ [B "out"],
      None
    ; "a move for where paths join is made at once, where the other path writes",
      [ LIVE [x 3; x 4; x 5]; CMPI (x 5, 0); BEQ "side"
      ; move 9 3; PUT (x 4, x 9); LIVE [x 4]; LAB "join"; LIVE [x 4]; B "out"
      ; LAB "side"; ADDI (x 4, x 5, 1); B "join" ],
      Some
        [ CMPI (x 5, 0); BEQ "side"; move 4 3; LAB "join"; B "out"
        ; LAB "side"; ADDI (x 4, x 5, 1); B "join" ]
    ; "it is no move if the value is there",
      [move 9 4; PUT (x 4, x 9); LIVE [x 4]; B "out"],
      Some [B "out"]
    ; "it waits if another value is there",
      [move 4 5; move 9 3; PUT (x 4, x 9); LIVE [x 4; x 5]; B "out"],
      Some [move 4 3; B "out"]
    ; "a name without a value takes its own register",
      [move 9 3; LIVE [x 9]; PUT (x 4, x 9); LIVE [x 4]; LAB "join"; B "out"],
      Some [move 4 3; LAB "join"; B "out"]
    ; "unless another value is there",
      [ move 6 4; move 9 3; LIVE [x 6; x 9]; PUT (x 4, x 9); LIVE [x 4; x 6]
      ; B "out" ],
      Some [move 6 4; move 4 3; B "out"]
    ; "the register it took is in use from then on",
      [ LIVE [x 3; x 5; x 8]; move 9 8; LIVE [x 3; x 5; x 9]; PUT (x 4, x 9)
      ; move 7 5; move 5 3; ADDI (x 3, x 3, 1)
      ; LIVE [x 3; x 4; x 5; x 7]; B "out" ],
      Some
        [ move 4 8; move 6 3; ADDI (x 3, x 3, 1); move 7 5; move 5 6
        ; B "out" ]
    ] in
  let late code =
    try Some (Aarch64.Late_moves.run ~entered:(( = ) "entry") code)
    with Aarch64.Late_moves.Stuck _ -> None in
  let show = function
      None -> "  (as it was)"
    | Some code ->
        String.concat "; " (List.map (fun i ->
          match i with
            CALL (f, _, _, _) -> "CALL " ^ f
          | PUT (d, s) ->
              Printf.sprintf "PUT %s, %s" (Register.to_string d)
                (Register.to_string s)
          | i -> String.trim (Code.emit i)) code) in
  let wrong = List.filter_map (fun (what, code, expected) ->
    let got = late code in
    Printf.printf "%s:\n  %s\n  => %s\n" what (show (Some code)) (show got);
    if got = expected then None else Some what) cases in
  (* Code that is used as it was written: without the markers *)
  let written =
    Aarch64.Late_moves.plain [LIVE [x 9]; PUT (x 4, x 9); B "out"] in
  Printf.printf "as it was written:\n  => %s\n" (show (Some written));
  let wrong =
    wrong @ (if written = [move 4 9; B "out"] then [] else ["as written"]) in
  (* The cases name the registers of the layout that programs have *)
  let wrong = if Register.places < 23 then [] else wrong in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** A copy that is matched next is lent: what the code generator finds at
    a substitute. No source gives a drop between a copy and its match, so
    the terms are written in Axil here. *)
let run_lent_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open Axil.Types.AxilBase in
  let open Axil.Types.AxilTypes in
  let int = Ext Common.External.Int in
  let v = Ident.mk "v" and w = Ident.mk "w" and x = Ident.mk "x" in
  let a = Ident.mk "a" and b = Ident.mk "b" and c = Ident.mk "c" in
  let n = Ident.mk "n" in
  let d = Path.of_string "d" in
  let path = Path.of_string "box" in
  let mk: xtor =
    { name = Path.of_string "box_mk"; quantified = []; existentials = []
    ; argument_types = [Prd int]; main = Sgn (path, []); original_index = 0 } in
  let box: dec =
    { name = path; data_sort = Common.Types.Data; usage = Common.Uses.Unr
    ; param_kinds = []; type_args = []; xtors = [mk] } in
  let box_typ = Prd (Sgn (path, [])) in
  let matched u = ATerms.Switch (u, box, [(mk.name, [], [n], ATerms.End)]) in
  let sub mapping body = ATerms.Substitute (mapping, body) in
  let same = List.map (fun u -> (u, u)) in
  let copy = (a, v) :: (b, v) :: same [w; x] in
  let values = [(v, box_typ); (w, box_typ); (x, Prd int)] in
  let copies = [(a, box_typ); (b, box_typ); (w, box_typ); (x, Prd int)] in
  let after: ATerms.definition =
    { path = Path.of_string "after"; term_params = copies
    ; body = ATerms.End } in
  (* At the substitute that a definition of these parameters starts with *)
  let lent params (body: ATerms.command) =
    let def: ATerms.definition = { path = d; term_params = params; body } in
    let defs = Path.of_list [(def.path, def); (after.path, after)] in
    match (Axil.Checked.check_definition defs def).body with
      Axil.Checked.CSubstitute { src_ctx; mapping; body; _ } ->
        Option.map (fun (source, copy) -> (Ident.name source, Ident.name copy))
          (Sequent.Compile_aarch64.lent_copy src_ctx mapping body)
    | _ -> failwith "not a substitute" in
  let again = sub ((c, a) :: (n, a) :: same [b; w; x]) (matched c) in
  let cases =
    [ "a copy is matched at once",
      lent values (sub copy (matched a)), Some ("v", "a")
    ; "one of three copies is matched",
      lent values (sub ((c, v) :: copy) (matched c)), Some ("v", "c")
    ; "a value is built between",
      lent values (sub copy (ATerms.Lit (1L, n, ATerms.Let
        { v = c; dec = box; xtor = mk.name; captured_ctx = [n]
        ; remaining_ctx = [a; b; w; x]
        ; body = sub (same [a; c; b; w; x]) (matched a) }))),
      Some ("v", "a")
    ; "the copy gets another name between",
      lent values (sub copy (sub ((c, a) :: same [b; w; x]) (matched c))),
      Some ("v", "a")
    ; "an int is dropped between",
      lent values (sub copy (sub (same [a; b; w]) (matched a))),
      Some ("v", "a")
    ; "a value is dropped where the copy is made",
      lent values (sub ((a, v) :: (b, v) :: same [x]) (matched a)),
      Some ("v", "a")
    ; "another value is dropped between",
      lent values (sub copy (sub (same [a; b; x]) (matched a))), None
    ; "the other copy is dropped between",
      lent values (sub copy (sub (same [a; w; x]) (matched a))), None
    ; "the copy is copied again: where it is made", lent values (sub copy again),
      None
    ; "the copy is copied again: where that is", lent copies again,
      Some ("a", "c")
    ; "a value is moved and matched",
      lent values (sub ((a, v) :: same [w; x]) (matched a)), None
    ; "another value is matched",
      lent values (sub ((w, w) :: (a, v) :: (b, v) :: same [x]) (matched w)),
      None
    ; "a jump comes before the match",
      lent values (sub copy (ATerms.Jump (after.path, [a; b; w; x]))), None
    ; "a branch comes before the match",
      lent values (sub copy (ATerms.If
        (Common.External.Nonzero x, matched a, matched a))), None
    ] in
  let wrong = List.filter_map (fun (what, got, expected) ->
    Printf.printf "%s: %s\n" what
      (match got with
        Some (source, copy) -> source ^ " is lent as " ^ copy
      | None -> "nothing is lent");
    if got = expected then None else Some what) cases in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** The store that takes the block of a matched value, and what stays in
    the block: what the code generator finds after a clause, for a value
    that may be shared (the code up to the store is then made twice) and
    for one that is linear. The clause is cell_mk(n, b), beside w. *)
let run_reuse_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open Axil.Types.AxilBase in
  let open Axil.Types.AxilTypes in
  let module C = Sequent.Compile_aarch64 in
  let module E = Common.External in
  let int = Ext E.Int in
  let var = Ident.mk in
  let dec name data_sort xtors: dec =
    { name = Path.of_string name; data_sort; usage = Common.Uses.Unr
    ; param_kinds = []; type_args = []; xtors } in
  let xtor name args (main: string): xtor =
    { name = Path.of_string name; quantified = []; existentials = []
    ; argument_types = args; main = Sgn (Path.of_string main, [])
    ; original_index = 0 } in
  let box_mk = xtor "box_mk" [Prd int] "box" in
  let box = dec "box" Common.Types.Data [box_mk] in
  let box_typ = Sgn (box.name, []) in
  let cell_mk = xtor "cell_mk" [Prd int; Prd box_typ] "cell" in
  let cell = dec "cell" Common.Types.Data [cell_mk] in
  let cell_typ = Sgn (cell.name, []) in
  let obj = dec "obj" Common.Types.Codata [] in
  let decs = Path.of_list
    (List.map (fun (d: dec) -> (d.name, d)) [box; cell; obj]) in
  let c = var "c" and n = var "n" and b = var "b" and w = var "w" in
  let d = var "d" and dn = var "dn" and db = var "db" in
  let v = var "v" and m = var "m" and f = var "f" in
  let a = var "a" and e = var "e" in
  let same = List.map (fun u -> (u, u)) in
  let keep vars body = ATerms.Substitute (same vars, body) in
  let built held rest body =
    ATerms.Let
      { v; dec = cell; xtor = cell_mk.name; captured_ctx = held
      ; remaining_ctx = rest; body } in
  let after: ATerms.definition =
    { path = Path.of_string "after"; term_params = [(v, Prd cell_typ)]
    ; body = ATerms.End } in
  (* What stays, by its name at the store, for a clause with this body *)
  let next ?(dest=false) ~tested (body: ATerms.command) =
    let def: ATerms.definition =
      { path = Path.of_string "d"
      ; term_params =
          [(c, Prd cell_typ); (w, Prd box_typ)] @
          (if dest then [(d, Prd (Dest cell_typ))] else [])
      ; body = ATerms.Switch (c, cell, [(cell_mk.name, [], [n; b], body)]) } in
    let defs = Path.of_list [(def.path, def); (after.path, after)] in
    match (Axil.Checked.check_definition defs def).body with
      Axil.Checked.CSwitch { branches = [branch]; _ } ->
        let first = List.mapi (fun i (x, _) ->
          { C.var = x; field = ACode.Offset.fields_per_block - 1 - i
          ; loaded = false }) branch.args in
        (match C.stores_next ~threads:false decs C.Data ~tested first
                 branch.body with
          None -> "no store"
        | Some [] -> "a store, nothing stays"
        | Some kept ->
            "a store, stay: " ^ String.concat ", " (List.map (fun (k: C.kept) ->
              Ident.name k.var ^ (if k.loaded then " (read)" else "")) kept))
    | _ -> failwith "not a match" in
  let both body = (next ~tested:true body, next ~tested:false body) in
  let cases =
    [ "the same values are stored again",
      both (built [n; b] [w] ATerms.End),
      ("a store, stay: n, b", "a store, stay: b")
    ; "another value takes a field",
      both (keep [n; w; b] (built [n; w] [b] ATerms.End)),
      ("a store, stay: n", "a store, nothing stays")
    ; "a value is read on the way",
      both (ATerms.Binop (E.Add, n, E.Variable n, m,
        keep [n; b; w] (built [n; b] [w] ATerms.End))),
      ("a store, stay: n (read), b", "a store, stay: b")
    ; "a closure is made on the way",
      both (ATerms.New
        { v = f; dec = obj; captured_ctx = []; remaining_ctx = [n; b; w]
        ; branches = []; body = keep [n; b; w] (built [n; b] [w] ATerms.End) }),
      ("no store", "a store, stay: b")
    ; "a copy is lent on the way",
      both (ATerms.Substitute ([(n, n); (a, b); (e, b); (w, w)],
        built [n; a] [e; w]
          (ATerms.Switch (e, box, [(box_mk.name, [], [m], ATerms.End)])))),
      ("no store", "a store, stay: a (read)")
    ; "an unfold takes the block",
      (let body =
         keep [d; n; b; w] (ATerms.Unfold ([dn; db], d, cell, cell_mk.name,
           keep [dn; n; db; b; w] (ATerms.Fill (dn, n, int,
             ATerms.Fill (db, b, box_typ, ATerms.End))))) in
       (next ~dest:true ~tested:true body, next ~dest:true ~tested:false body)),
      ("a store, nothing stays", "a store, nothing stays")
    ; "a branch comes first",
      both (ATerms.If (E.Nonzero n,
        built [n; b] [w] ATerms.End, built [n; b] [w] ATerms.End)),
      ("no store", "no store")
    ; "the value goes straight to a clause, without a block",
      both (keep [n; b] (built [n; b] [] (ATerms.Jump (after.path, [v])))),
      ("no store", "no store")
    ] in
  let wrong = List.filter_map (fun (what, (tested, linear), expected) ->
    Printf.printf "%s:\n  may be shared: %s\n  linear: %s\n" what tested linear;
    if (tested, linear) = expected then None else Some what) cases in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** A main written in Axil, with the definitions it jumps to: they have
    to pass the Axil check, and are compiled and run *)
let run_axil_program ?(defs=[]) ~name ~expected
    (decs: Axil.Types.AxilTypes.dec list) (body: ATerms.command) =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let main: ATerms.definition =
    { path = Path.of_string "main"; term_params = []; body } in
  let decs = Path.of_list
    (List.map (fun (d: Axil.Types.AxilTypes.dec) -> (d.name, d)) decs) in
  List.iter (fun (def: ATerms.definition) ->
    Printf.printf "%s:\n%s\n\n" (Path.name def.path)
      (APrint.command_to_string def.body)) (main :: defs);
  let table = Path.of_list
    (List.map (fun (def: ATerms.definition) -> (def.path, def)) defs) in
  let ctx = ATerms.make_tc_context decs table in
  let checked = List.find_map (fun def ->
    match ATerms.check_def ctx def with Ok _ -> None | Error e -> Some e)
    (main :: defs) in
  let ran =
    match Pipe.EmitStage.compile Pipe.EmitStage.AARCH64 decs main table with
      Ok (code, _) -> Pipe.EmitStage.eval ~max_steps:5000 code
    | Error reports -> Error (Diagnostic.render_all reports) in
  (match checked, ran with
    Some e, _ ->
      Printf.printf "FAIL ✗ (%s)\n" (APrint.check_error_to_string e)
  | None, Error msg -> Printf.printf "FAIL ✗: %s\n" msg
  | None, Ok (actual, _, _) when actual <> expected ->
      Printf.printf "FAIL ✗ (expected %d, got %d)\n" expected actual
  | None, Ok _ when !Sequent.Compile_aarch64.given_up <> 0 ->
      Printf.printf "FAIL ✗ (moves are not made late)\n"
  | None, Ok _ ->
      Printf.printf "PASS ✓ (expected %d)\n" expected;
      incr pass_count);
  print_newline ()

(** A lent match that is run, on terms that no source gives. The root of
    an alloc is copied and matched while it leads to the value it was
    filled with. Of three copies one is matched and one dropped. Blocks
    are taken after each: one that was given back too early is written
    over before its other copy is read. *)
let run_lent_axil_test ~name ~expected =
  let open Axil.Types.AxilBase in
  let open Axil.Types.AxilTypes in
  let module E = Common.External in
  let var = Ident.mk in
  let path = Path.of_string "box" in
  let mk: xtor =
    { name = Path.of_string "box_mk"; quantified = []; existentials = []
    ; argument_types = [Prd (Ext E.Int)]; main = Sgn (path, [])
    ; original_index = 0 } in
  let box: dec =
    { name = path; data_sort = Common.Types.Data; usage = Common.Uses.Unr
    ; param_kinds = []; type_args = []; xtors = [mk] } in
  let box_typ = Sgn (path, []) in
  let same = List.map (fun u -> (u, u)) in
  let keep vars body = ATerms.Substitute (same vars, body) in
  (* let g = box_mk(n), beside the values of rest *)
  let boxed n g rest body =
    let h = var "h" in
    ATerms.Lit (n, h, ATerms.Let
      { v = g; dec = box; xtor = mk.name; captured_ctx = [h]
      ; remaining_ctx = rest; body }) in
  let rec built boxes made rest body =
    match boxes with
      [] -> body
    | (g, n) :: more ->
        boxed n g (made @ rest) (built more (g :: made) rest body) in
  let opened u n body = ATerms.Switch (u, box, [(mk.name, [], [n], body)]) in
  (* into = x * weight + y *)
  let added x weight y into body =
    let t = var "t" in
    ATerms.Binop (E.Mul, x, E.Literal weight, t,
      ATerms.Binop (E.Add, t, E.Variable y, into, body)) in
  let rec opened_all boxes sum body =
    match boxes with
      [] -> body sum
    | (g, _) :: more ->
        let n = var ("n" ^ Ident.name g) and next = var ("s" ^ Ident.name g) in
        keep (g :: List.map fst more @ [sum])
          (opened g n (added n 1L sum next (opened_all more next body))) in
  let v = var "v" and d = var "d" and b = var "b" in
  let a = var "a" and c = var "c" and e = var "e" in
  let e1 = var "e1" and e2 = var "e2" and e3 = var "e3" in
  let f1 = var "f1" and g0 = var "g0" in
  let m = var "m" and k = var "k" and j = var "j" and i = var "i" in
  let s1 = var "s1" and s2 = var "s2" and s3 = var "s3" in
  let boxes = [(var "g1", 9L); (var "g2", 11L); (var "g3", 13L); (var "g4", 15L)] in
  let result sum = keep [sum] (ATerms.Ret (Ext E.Int, sum)) in
  (* In e, s1: a value is built and e1 gets another name before it is
    matched; e3 is dropped after that, and e2 is read last *)
  let three =
    ATerms.Substitute ((e1, e) :: (e2, e) :: (e3, e) :: same [s1],
      boxed 1L g0 [e1; e2; e3; s1]
        (ATerms.Substitute ((f1, e1) :: same [g0; e2; e3; s1],
          opened f1 j (added j 1L s1 s2
            (keep [e2; s2]
              (built boxes [] [e2; s2]
                (keep (e2 :: List.map fst boxes @ [s2])
                  (opened e2 i
                    (added i 3L s2 s3 (opened_all boxes s3 result))))))))))
  in
  (* The root v is filled with b; c is read after a block was taken *)
  let body =
    ATerms.Alloc (v, d, box_typ,
      boxed 7L b [d; v]
        (keep [d; b; v]
          (ATerms.Fill (d, b, box_typ,
            ATerms.Substitute ([(a, v); (c, v)],
              opened a m
                (boxed 100L e [m; c]
                  (keep [c; e; m]
                    (opened c k
                      (added k 10L m s1 (keep [e; s1] three)))))))))) in
  run_axil_program ~name ~expected [box] body

(** Thunks that are run, on terms that no source gives. A thunk is the
    words of its closure, and the root of an alloc at its type is told
    from it by its second word. Such a root is copied, and one copy called
    while the other still needs the root; the other goes into a second
    root and is called through both, by a definition that starts with the
    match. Then a thunk that is no root, called as a copy and once more:
    a block is taken between, so a closure given back at the first call
    is written over. The last thunk goes straight to the clause of a
    definition. *)
let run_thunk_axil_test ~name ~expected =
  let open Axil.Types.AxilBase in
  let open Axil.Types.AxilTypes in
  let module E = Common.External in
  let module Prim = Common.Types.Prim in
  let var = Ident.mk in
  let int = Ext E.Int in
  let fn_path = Path.of_string "fn" in
  let apply: xtor =
    { name = Path.of_string "fn_apply"; quantified = []; existentials = []
    ; argument_types = [Cns int; Prd int]; main = Sgn (fn_path, [])
    ; original_index = 0 } in
  let fn: dec =
    { name = fn_path; data_sort = Common.Types.Codata; usage = Common.Uses.Unr
    ; param_kinds = []; type_args = []; xtors = [apply] } in
  let thunk: xtor =
    { name = Prim.thunk_sym; quantified = []; existentials = []
    ; argument_types = [Cns (Sgn (fn_path, []))]
    ; main = Sgn (Prim.raise_sym, []); original_index = 0 } in
  let raise_dec: dec =
    { name = Prim.raise_sym; data_sort = Common.Types.Data
    ; usage = Common.Uses.Unr; param_kinds = []; type_args = []
    ; xtors = [thunk] } in
  let thunk_typ = Sgn (Prim.raise_sym, []) in
  let same = List.map (fun u -> (u, u)) in
  let keep vars body = ATerms.Substitute (same vars, body) in
  (* c = new { apply(k, x) => k(x op h) }, which holds h, beside rest *)
  let closure op h c rest body =
    let k = var "k" and x = var "x" and r = var "r" in
    ATerms.New
      { v = c; dec = fn; captured_ctx = [h]; remaining_ctx = rest
      ; branches = [(apply.name, [], [k; x],
          ATerms.Binop (op, x, E.Variable h, r,
            keep [k; r] (ATerms.Axiom (E.Int, r, k))))]
      ; body } in
  let wrapped c t rest body =
    ATerms.Let
      { v = t; dec = raise_dec; xtor = thunk.name; captured_ctx = [c]
      ; remaining_ctx = rest; body } in
  (* let t = thunk(a closure for x op n), beside rest *)
  let func op n t rest body =
    let h = var "h" and c = var "c" in
    ATerms.Lit (n, h, closure op h c rest (wrapped c t rest body)) in
  let invoked g k x = ATerms.Invoke (g, fn, apply.name, [k; x]) in
  (* call(f, k, x) = k(f(x)): it starts with the match of f *)
  let call: ATerms.definition =
    let f = var "f" and g = var "g" and k = var "k" and x = var "x" in
    { path = Path.of_string "call"
    ; term_params = [(f, Prd thunk_typ); (k, Cns int); (x, Prd int)]
    ; body = ATerms.Switch (f, raise_dec,
        [(thunk.name, [], [g], invoked g k x)]) } in
  (* finish(f) returns f(20) *)
  let finish: ATerms.definition =
    let f = var "f" and g = var "g" and k = var "k" and x = var "x" in
    let q = var "q" and r = var "r" and fin = var "fin" in
    { path = Path.of_string "finish"; term_params = [(f, Prd thunk_typ)]
    ; body = ATerms.Switch (f, raise_dec, [(thunk.name, [], [g],
        ATerms.Lit (20L, x, ATerms.Lit (0L, q,
          keep [q; g; x] (ATerms.NewInt
            { ty = E.Int; k; v = r; captured_ctx = [q]
            ; remaining_ctx = [g; x]
            ; branch = ATerms.Binop (E.Add, r, E.Variable q, fin,
                keep [fin] (ATerms.Ret (int, fin)))
            ; cont = keep [g; k; x] (invoked g k x) }))))]) } in
  (* r = f(x), then the rest with what is kept; f is not kept. What a
    closure holds is at the head of the context when it is made. *)
  let called ?(by_jump=false) f x r kept rest =
    let k = var "k" and g = var "g" in
    keep (kept @ [f; x]) (ATerms.NewInt
      { ty = E.Int; k; v = r; captured_ctx = kept; remaining_ctx = [f; x]
      ; branch = rest
      ; cont = keep [f; k; x]
          (if by_jump then ATerms.Jump (call.path, [f; k; x])
           else ATerms.Switch (f, raise_dec,
             [(thunk.name, [], [g], invoked g k x)]))
      }) in
  let v1 = var "v1" and d1 = var "d1" and v2 = var "v2" and d2 = var "d2" in
  let t = var "t" and a = var "a" and b = var "b" in
  let t2 = var "t2" and t3 = var "t3" and t4 = var "t4" in
  let x = var "x" and z = var "z" and w = var "w" in
  let r1 = var "r1" and r2 = var "r2" and r3 = var "r3" and r4 = var "r4" in
  let s2 = var "s2" and out = var "out" in
  let c5 = var "c5" and t5 = var "t5" in
  (* In w, r4: a thunk that is made and passed on alone *)
  let last =
    ATerms.Binop (E.Add, r4, E.Variable w, out,
      keep [out]
        (closure E.Add out c5 []
          (wrapped c5 t5 [] (ATerms.Jump (finish.path, [t5]))))) in
  (* In z, r2: a thunk that is no root, called as a copy and once more *)
  let twice =
    ATerms.Binop (E.Add, r2, E.Variable z, s2,
      keep [s2]
        (func E.Mul 7L t2 [s2]
          (ATerms.Substitute ((t3, t2) :: (t4, t2) :: same [s2],
            called t3 s2 r3 [t4]
              (ATerms.Lit (3L, w, called t4 r3 r4 [w] last)))))) in
  (* In b, r1: the root b goes into a second root, which call gets *)
  let nested =
    ATerms.Alloc (v2, d2, thunk_typ,
      keep [d2; b; v2; r1]
        (ATerms.Fill (d2, b, thunk_typ,
          ATerms.Lit (1000L, z, called ~by_jump:true v2 r1 r2 [z] twice)))) in
  let body =
    ATerms.Alloc (v1, d1, thunk_typ,
      func E.Add 5L t [d1; v1]
        (keep [d1; t; v1]
          (ATerms.Fill (d1, t, thunk_typ,
            ATerms.Substitute ([(a, v1); (b, v1)],
              ATerms.Lit (1L, x, called a x r1 [b] nested)))))) in
  run_axil_program ~defs:[call; finish] ~name ~expected [fn; raise_dec] body

(** What a let or a new holds is the head of the context, and the rest of
    it goes on in its order: the code generator reads the values by their
    places. The Axil check refuses every other split; a substitute before
    the binding makes the right one. *)
let run_split_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open Axil.Types.AxilBase in
  let open Axil.Types.AxilTypes in
  let int = Ext Common.External.Int in
  let a = Ident.mk "a" and b = Ident.mk "b" and c = Ident.mk "c" in
  let f = Ident.mk "f" and p = Ident.mk "p" in
  let dec name data_sort xtors: dec =
    { name; data_sort; usage = Common.Uses.Unr; param_kinds = []
    ; type_args = []; xtors } in
  let obj = dec (Path.of_string "obj") Common.Types.Codata [] in
  let box_path = Path.of_string "box" in
  let mk: xtor =
    { name = Path.of_string "box_mk"; quantified = []; existentials = []
    ; argument_types = [Prd int]; main = Sgn (box_path, [])
    ; original_index = 0 } in
  let box = dec box_path Common.Types.Data [mk] in
  let decs = Path.of_list [(obj.name, obj); (box.name, box)] in
  (* The context is a, b, c *)
  let check (body: ATerms.command) =
    let def: ATerms.definition =
      { path = Path.of_string "d"
      ; term_params = [(a, Prd int); (b, Prd int); (c, Prd int)]; body } in
    let defs = Path.of_list [(def.path, def)] in
    ATerms.check_def (ATerms.make_tc_context decs defs) def in
  let forms: (string * (Ident.t list -> Ident.t list -> ATerms.command)) list =
    [ "let", (fun held rest -> ATerms.Let
        { v = f; dec = box; xtor = mk.name; captured_ctx = held
        ; remaining_ctx = rest; body = ATerms.End })
    ; "new", (fun held rest -> ATerms.New
        { v = f; dec = obj; captured_ctx = held; remaining_ctx = rest
        ; branches = []; body = ATerms.End })
    ; "new at an int", (fun held rest -> ATerms.NewInt
        { ty = Common.External.Int; k = f; v = p; captured_ctx = held
        ; remaining_ctx = rest; branch = ATerms.End; cont = ATerms.End })
    ; "new at a destination", (fun held rest -> ATerms.NewDest
        { k = f; d = p; ty = int; captured_ctx = held; remaining_ctx = rest
        ; branch = ATerms.End; cont = ATerms.End })
    ] in
  let accepted = function Ok _ -> true | Error _ -> false in
  let refused = function
      Error (ATerms.ContextSplit _) -> true | _ -> false in
  let splits =
    [ "the head held", [a], [b; c], accepted
    ; "another value held", [b], [a; c], refused
    ; "the rest in another order", [a], [c; b], refused
    ; "a value neither held nor passed on", [a], [b], refused
    ; "a value held and passed on", [a], [a; b; c], refused
    ] in
  let names vars = String.concat ", " (List.map Ident.name vars) in
  let wrong = List.concat_map (fun (form, term) ->
    List.filter_map (fun (what, held, rest, expected) ->
      let result = check (term held rest) in
      Printf.printf "%s holds %s, then %s: %s\n" form (names held) (names rest)
        (match result with
          Ok _ -> "accepted"
        | Error e -> APrint.check_error_to_string e);
      if expected result then None else Some (form ^ ", " ^ what)) splits
  ) forms in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** The matches that the root of an alloc can come to: only those look for
    one. A root is followed under its names, into a field and out of it,
    into a definition, into a closure and to a method; one that is filled
    into a destination is lost from sight, and then every match looks. *)
let run_roots_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open Axil.Types.AxilBase in
  let open Axil.Types.AxilTypes in
  let int = Ext Common.External.Int in
  let var = Ident.mk in
  let dec name data_sort xtors: dec =
    { name; data_sort; usage = Common.Uses.Unr; param_kinds = []
    ; type_args = []; xtors } in
  let xtor name arguments main: xtor =
    { name = Path.of_string name; quantified = []; existentials = []
    ; argument_types = arguments; main = Sgn (main, []); original_index = 0 }
  in
  let item_path = Path.of_string "item" in
  let item_typ = Sgn (item_path, []) in
  let mk = xtor "item_mk" [Prd int] item_path in
  let item = dec item_path Common.Types.Data [mk] in
  let pair_path = Path.of_string "pair" in
  let pair_mk = xtor "pair_mk" [Prd item_typ; Prd item_typ] pair_path in
  let pair = dec pair_path Common.Types.Data [pair_mk] in
  let obj_path = Path.of_string "obj" in
  let run = xtor "obj_run" [Prd item_typ; Prd item_typ] obj_path in
  let obj = dec obj_path Common.Types.Codata [run] in
  let decs = Path.of_list
    (List.map (fun (d: dec) -> (d.name, d)) [item; pair; obj]) in
  let same = List.map (fun u -> (u, u)) in
  let keep vars body = ATerms.Substitute (same vars, body) in
  (* A match of u, an item, which has to be the head of the context *)
  let opened u body =
    ATerms.Switch (u, item, [(mk.name, [], [var "n"], body)]) in
  (* let v = item_mk(1), beside rest *)
  let made v rest body =
    let h = var "h" in
    ATerms.Lit (1L, h, ATerms.Let
      { v; dec = item; xtor = mk.name; captured_ctx = [h]
      ; remaining_ctx = rest; body }) in
  let def name params body: ATerms.definition =
    { path = Path.of_string name; term_params = params; body } in
  let r = var "r" and d = var "d" in
  let alloc body = ATerms.Alloc (r, d, item_typ, body) in
  let a = var "a" and b = var "b" and v = var "v" and p = var "p" in
  let x = var "x" and y = var "y" and q = var "q" and f = var "f" in
  let rc = var "rc" and ri = var "ri" and s = var "s" and t = var "t" in
  let pb = var "pb" and r2 = var "r2" and d2 = var "d2" in
  let dest = Prd (Dest item_typ) in
  let unpack = def "unpack" [(pb, Prd (Sgn (pair_path, []))); (d, dest)]
    (ATerms.Switch (pb, pair, [(pair_mk.name, [], [x; y],
      opened x (keep [y; d] (opened y ATerms.End)))])) in
  let taken = def "taken" [(q, Prd item_typ); (d, dest)]
    (opened q ATerms.End) in
  let defs =
    [ def "direct" [] (alloc (keep [r; d] (opened r ATerms.End)))
    ; def "copied" []
        (alloc (ATerms.Substitute ((a, r) :: (b, r) :: same [d],
          opened a ATerms.End)))
    ; def "built" [] (made v [] (opened v ATerms.End))
    ; def "packed" []
        (alloc (made v [d; r] (keep [r; v; d] (ATerms.Let
          { v = p; dec = pair; xtor = pair_mk.name; captured_ctx = [r; v]
          ; remaining_ctx = [d]
          ; body = ATerms.Jump (unpack.path, [p; d]) }))))
    ; unpack
    ; def "passed" [] (alloc (keep [r; d] (ATerms.Jump (taken.path, [r; d]))))
    ; taken
    ; def "held" []
        (alloc (ATerms.Substitute ((rc, r) :: (ri, r) :: same [d],
          ATerms.New
            { v = f; dec = obj; captured_ctx = [rc]; remaining_ctx = [ri; d]
            ; branches = [(run.name, [], [s; t],
                opened rc (keep [s; t]
                  (opened s (keep [t] (opened t ATerms.End)))))]
            ; body = made v [f; ri; d] (keep [f; ri; v; d]
                (ATerms.Invoke (f, obj, run.name, [ri; v]))) })))
    ] in
  let filled = def "filled" []
    (alloc (ATerms.Alloc (r2, d2, item_typ,
      keep [d2; r; r2; d] (ATerms.Fill (d2, r, item_typ, ATerms.End))))) in
  let judged (defs: ATerms.definition list) =
    let table = Path.of_list
      (List.map (fun (def: ATerms.definition) -> (def.path, def)) defs) in
    let ctx = ATerms.make_tc_context decs table in
    let refused = List.find_map (fun (def: ATerms.definition) ->
      match ATerms.check_def ctx def with
        Ok _ -> None
      | Error e ->
          Some (Path.name def.path ^ ": " ^ APrint.check_error_to_string e)
    ) defs in
    let roots = Sequent.Compile_aarch64.root_matches
      (Axil.Checked.check_definitions table) in
    let matched = List.sort compare (List.filter_map (function
        Axil.Checked.CSwitch { v; _ } -> Some (Ident.name v)
      | _ -> None) roots.matches) in
    (refused, roots.anywhere, matched) in
  let show (refused, anywhere, matched) =
    match refused with
      Some report -> "refused: " ^ report
    | None ->
        (if anywhere then "every match"
         else "the matches of " ^ String.concat ", " matched) in
  let cases =
    [ "the definitions", judged defs,
      (None, false, ["a"; "q"; "r"; "rc"; "s"; "x"])
    ; "with a root that is filled into a destination",
      judged (filled :: defs), (None, true, ["a"; "q"; "r"; "rc"; "s"; "x"])
    ] in
  let wrong = List.filter_map (fun (what, got, expected) ->
    Printf.printf "%s: %s\n" what (show got);
    if got = expected then None else Some what) cases in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** What Reduce does with a continuation that is returned to from several
    places, and what Lift makes of the joins that are left. The terms are
    written in Focused: no source gives a join for a destination or for a
    return, nor one that stays for an object. A run of n operators is
    shown as "n ops". *)
let run_join_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let open Focused.Types.FocusedBase in
  let open Focused.Types.FocusedTypes in
  let module T = FTerms in
  let module R = Focused.Reduce in
  let module E = Common.External in
  let module M = Focused.Semantics in
  let int = Ext E.Int in
  let var = Ident.mk in
  let path = Path.of_string in
  let xtor (name: Path.t) args main: xtor =
    { name; quantified = []; existentials = []; argument_types = args; main
    ; original_index = 0 } in
  let dec (name: Path.t) data_sort type_args xtors: dec =
    { name; data_sort; usage = Common.Uses.Unr; param_kinds = []; type_args
    ; xtors } in
  let shape_path = path "shape" in
  let shape_typ = Sgn (shape_path, []) in
  let open_typ = Sgn (shape_path, [TVar (var "i")]) in
  let dot = xtor (path "dot") [] shape_typ in
  let line = xtor (path "line") [Prd int] shape_typ in
  let shape = dec shape_path Common.Types.Data [] [dot; line] in
  let fn_path = path "fn" in
  let call = xtor (path "call") [Prd int; Cns int] (Sgn (fn_path, [])) in
  let fn = dec fn_path Common.Types.Codata [] [call] in
  let lower_path = Common.Types.Prim.lower_sym in
  let return =
    xtor Common.Types.Prim.return_sym [Prd int] (Sgn (lower_path, [int])) in
  let lower = dec lower_path Common.Types.Codata [int] [return] in
  let lack_path = Common.Types.Prim.lack_sym in
  let lack_typ = Sgn (lack_path, [int; shape_typ]) in
  let mk =
    xtor Common.Types.Prim.lack_ctor_sym [Prd int; Prd shape_typ] lack_typ in
  let lack = dec lack_path Common.Types.Data [int; shape_typ] [mk] in
  let decs = Path.of_list
    (List.map (fun (d: dec) -> (d.name, d)) [shape; fn; lower; lack]) in
  let a = var "a" and b = var "b" and c = var "c" and w = var "w" in
  let out = var "out" and k = var "k" and v = var "v" and y = var "y" in
  let z = var "z" and z1 = var "z1" and z2 = var "z2" and x = var "x" in
  let n = var "n" and m = var "m" and f = var "f" and r = var "r" in
  let p = var "p" and s = var "s" and t = var "t" in
  let d = var "d" and d1 = var "d1" and d2 = var "d2" in
  let bv = var "bv" and bd = var "bd" and lk = var "lk" in
  let test = E.Nonzero c in
  let ret u = T.Axiom (E.Int, u, out) in
  (* count additions, the first of from and other, then the end *)
  let ops count from other (finish: Ident.t -> T.command) =
    let rec go i last =
      if i = count then finish last
      else
        let next = var ("r" ^ string_of_int i) in
        T.Binop (E.Add, last, E.Variable other, next, go (i + 1) next) in
    go 0 from in
  let large from other finish = ops 41 from other finish in
  let target name params: T.definition =
    { path = path name; term_params = params; body = T.End } in
  let make = target "make" [(c, Prd int); (x, Cns shape_typ)] in
  let use = target "use" [(z, Prd shape_typ); (r, Prd int); (out, Cns int)] in
  let pass = target "pass" [(k, Cns int)] in
  let keep = target "keep" [(f, Cns (Sgn (fn_path, [])))] in
  let hand = target "hand" [(k, Cns (Sgn (lower_path, [int])))] in
  let hold =
    target "hold" [(t, Prd open_typ); (r, Prd int); (out, Cns int)] in
  let targets = [make; use; pass; keep; hand; hold] in
  let rec show (cmd: T.command) : string =
    let names vars = String.concat ", " (List.map Ident.name vars) in
    let label l = match Path.as_ident l with
        Some id when String.length (Ident.name id) > 4
                     && String.sub (Ident.name id) 0 4 = "join" -> "join"
      | _ -> Path.name l in
    let branches bs = String.concat "; " (List.map (fun (xtor, _, vars, body) ->
      Printf.sprintf "%s(%s): %s" (Path.basename xtor) (names vars) (show body)
    ) bs) in
    match cmd with
      T.Let (u, _, xtor, args, body) ->
        Printf.sprintf "let %s = %s(%s); %s" (Ident.name u)
          (Path.basename xtor) (names args) (show body)
    | T.Switch (u, _, bs) ->
        Printf.sprintf "switch %s {%s}" (Ident.name u) (branches bs)
    | T.New (u, _, bs, body) ->
        Printf.sprintf "new %s {%s}; %s" (Ident.name u) (branches bs)
          (show body)
    | T.NewInt (_, u, param, branch, body)
    | T.NewDest (u, param, _, branch, body) ->
        Printf.sprintf "new %s {%s: %s}; %s" (Ident.name u) (Ident.name param)
          (show branch) (show body)
    | T.Join (l, params, body, rest) ->
        Printf.sprintf "join %s(%s) {%s}; %s" (label l)
          (names (List.map fst params)) (show body) (show rest)
    | T.Jump (l, args) -> Printf.sprintf "jump %s(%s)" (label l) (names args)
    | T.Invoke (u, _, xtor, args) ->
        Printf.sprintf "%s.%s(%s)" (Ident.name u) (Path.basename xtor)
          (names args)
    | T.Axiom (_, u, cont) | T.AxiomDest (_, u, cont) ->
        Printf.sprintf "<%s|%s>" (Ident.name u) (Ident.name cont)
    | T.Lit (i, u, body) ->
        Printf.sprintf "%s = %Ld; %s" (Ident.name u) i (show body)
    | T.Binop _ ->
        let rec run count = function
            T.Binop (_, _, _, _, body) -> run (count + 1) body
          | rest -> Printf.sprintf "%d ops; %s" count (show rest) in
        run 0 cmd
    | T.If (_, s1, s2) -> Printf.sprintf "if {%s} else {%s}" (show s1) (show s2)
    | T.Alloc (u, dest, _, body) ->
        Printf.sprintf "alloc %s %s; %s" (Ident.name u) (Ident.name dest)
          (show body)
    | T.Fill (dest, u, _, body) ->
        Printf.sprintf "fill %s %s; %s" (Ident.name dest) (Ident.name u)
          (show body)
    | T.Ret (_, u) -> "ret " ^ Ident.name u
    | T.End -> "end"
    | _ -> "?" in
  let reduced (cmd: T.command) = show (R.reduce_cmd cmd) in
  let table (defs: T.definition list) =
    Path.of_list (List.map (fun (def: T.definition) -> (def.path, def)) defs) in
  let accepted (defs: T.definition list) =
    let ctx = T.make_tc_context decs (table (defs @ targets)) in
    List.for_all (fun def -> Result.is_ok (T.check_def ctx def)) defs in
  (* The definitions that one with this body is in the end *)
  let definitions name params (cmd: T.command) : T.definition list =
    Focused.Lift.lift_def
      { path = path name; term_params = params; body = R.reduce_cmd cmd } in
  let lifted ?(check=true) name params (cmd: T.command) =
    let defs = definitions name params cmd in
    String.concat " | " (List.map (fun (def: T.definition) ->
      Printf.sprintf "%s(%s) = %s" (Path.name def.path)
        (String.concat ", " (List.map (fun (u, _) -> Ident.name u)
          def.term_params))
        (show def.body)) defs)
    ^ (if not check || accepted defs then "" else " (NOT ACCEPTED)") in
  let ints = List.map (fun u -> (u, Prd int)) in
  let twice (branch: T.command) =
    T.NewInt (E.Int, k, v, branch,
      T.If (test, T.Axiom (E.Int, a, k), T.Axiom (E.Int, b, k))) in
  (* What follows a value of shape, and the object that rebuilds the value *)
  let rebuilt l (body: T.command) =
    T.Join (l, [(z, Prd shape_typ)], body,
      T.New (x, shape,
        [ (dot.name, [], [], T.Let (z1, shape, dot.name, [], T.Jump (l, [z1])))
        ; (line.name, [], [n],
            T.Let (z2, shape, line.name, [n], T.Jump (l, [z2]))) ],
        T.Jump (make.path, [c; x]))) in
  let called args = T.Invoke (f, fn, call.name, args) in
  let object_of (cont: T.command) =
    T.New (f, fn,
      [(call.name, [], [x; r], large x w (fun last -> T.Axiom (E.Int, last, r)))],
      cont) in
  let returned u = T.Invoke (k, lower, return.name, [u]) in
  let run_main (defs: T.definition list) : string =
    match defs with
      [] -> "nothing"
    | main :: _ ->
        let ((final, env), _) =
          M.run (main.body, { M.empty_env with defs = table defs }) in
        (match final with
          T.Ret (_, u) ->
            (match M.lookup env u with
              M.IntVal i -> Int64.to_string i | _ -> "no int")
        | _ -> "stuck") in
  let l1 = R.fresh_label () and l2 = R.fresh_label () in
  (* 2 + 41 * 10, by a join that is too large to be copied *)
  let counted =
    T.Lit (2L, a, T.Lit (5L, b, T.Lit (1L, c, T.Lit (10L, w,
      T.Join (l1, [(v, Prd int)], large v w (fun last -> T.Ret (int, last)),
        T.If (test, T.Jump (l1, [a]), T.Jump (l1, [b]))))))) in
  let cases =
    [ "a small continuation is copied to its returns",
      reduced (twice (ops 2 v v ret)),
      "if {2 ops; <r1|out>} else {2 ops; <r1|out>}"
    ; "a large one is a join",
      reduced (twice (large v w ret)),
      "join join(v) {41 ops; <r40|out>}; if {jump join(a)} else {jump join(b)}"
    ; "with one return it is copied whatever its size",
      reduced (T.NewInt (E.Int, k, v, large v w ret, T.Axiom (E.Int, a, k))),
      "41 ops; <r40|out>"
    ; "a continuation that is also passed on stays",
      reduced (T.NewInt (E.Int, k, v, large v w ret,
        T.If (test, T.Axiom (E.Int, a, k), T.Jump (pass.path, [k])))),
      "new k {v: 41 ops; <r40|out>}; if {<a|k>} else {jump pass(k)}"
    ; "a join is a definition: its jumps pass what it reads",
      lifted "d" (ints [c; a; b; w] @ [(out, Cns int)])
        (twice (large v w ret)),
      "d(c, a, b, w, out) = if {jump d.join0(a, w, out)} else \
       {jump d.join0(b, w, out)} | d.join0(v, w, out) = 41 ops; <r40|out>"
    ; "a join that matches what each jump builds: a clause for each",
      reduced (rebuilt l1 (T.Switch (z, shape,
        [ (dot.name, [], [], ret a)
        ; (line.name, [], [m], large m w ret) ]))),
      "new x {dot(): <a|out>; line(n): 41 ops; <r40|out>}; jump make(c, x)"
    ; "a join that matches a value that its jumps only pass on stays",
      reduced (T.Join (l1, [(z, Prd shape_typ)],
        T.Switch (z, shape,
          [ (dot.name, [], [], large a w ret)
          ; (line.name, [], [m], large m w ret) ]),
        T.If (test, T.Jump (l1, [s]), T.Jump (l1, [t])))),
      "join join(z) {switch z {dot(): 41 ops; <r40|out>; \
       line(m): 41 ops; <r40|out>}}; if {jump join(s)} else {jump join(t)}"
    ; "a join that the methods of an object jump to",
      lifted "d" (ints [c; a; w] @ [(out, Cns int)])
        (rebuilt l1 (large a w (fun last ->
          T.Jump (use.path, [z; last; out])))),
      "d(c, a, w, out) = new x {dot(): let z1 = dot(); \
       jump d.join0(z1, a, w, out); line(n): let z2 = line(n); \
       jump d.join0(z2, a, w, out)}; jump make(c, x) | \
       d.join0(z, a, w, out) = 41 ops; jump use(z, r40, out)"
    ; "a continuation returned to in such a join stays",
      reduced (T.NewInt (E.Int, k, v, ret v,
        rebuilt l2 (large a w (fun last -> T.Axiom (E.Int, last, k))))),
      "new k {v: <v|out>}; join join(z) {41 ops; <r40|k>}; \
       new x {dot(): let z1 = dot(); jump join(z1); \
       line(n): let z2 = line(n); jump join(z2)}; jump make(c, x)"
    ; "so does one returned to in a join that such a join jumps to",
      reduced (T.NewInt (E.Int, k, v, ret v,
        T.Join (l1, [(y, Prd int)],
          large y w (fun last -> T.Axiom (E.Int, last, k)),
          rebuilt l2 (large a w (fun last ->
            T.If (test, T.Jump (l1, [last]), T.Jump (l1, [a]))))))),
      "new k {v: <v|out>}; join join(y) {41 ops; <r40|k>}; \
       join join(z) {41 ops; if {jump join(r40)} else {jump join(a)}}; \
       new x {dot(): let z1 = dot(); jump join(z1); \
       line(n): let z2 = line(n); jump join(z2)}; jump make(c, x)"
    ; "one returned to in a join of its own frame is copied there",
      reduced (T.NewInt (E.Int, k, v, ops 2 v v ret,
        T.NewInt (E.Int, x, y, large y w (fun last -> T.Axiom (E.Int, last, k)),
          T.If (test, T.Axiom (E.Int, a, x), T.Axiom (E.Int, b, x))))),
      "join join(y) {43 ops; <r1|out>}; if {jump join(a)} else {jump join(b)}"
    ; "one returned to in such a join and after it is copied to both",
      reduced (T.NewInt (E.Int, k, v, ops 2 v v ret,
        T.NewInt (E.Int, x, y, large y w (fun last -> T.Axiom (E.Int, last, k)),
          T.If (test, T.Axiom (E.Int, a, x),
            T.If (test, T.Axiom (E.Int, b, x), T.Axiom (E.Int, b, k)))))),
      "join join(y) {43 ops; <r1|out>}; if {jump join(a)} else \
       {if {jump join(b)} else {2 ops; <r1|out>}}"
    ; "a continuation that a join passes on stays",
      reduced (T.NewInt (E.Int, k, v, ret v,
        T.Join (l1, [(y, Prd int)],
          large y w (fun _ -> T.Jump (pass.path, [k])),
          T.If (test, T.Jump (l1, [a]),
            T.If (test, T.Jump (l1, [b]), T.Axiom (E.Int, a, k)))))),
      "new k {v: <v|out>}; join join(y) {41 ops; jump pass(k)}; \
       if {jump join(a)} else {if {jump join(b)} else {<a|k>}}"
    ; "an object that is only invoked is a join for its method",
      lifted "d" (ints [a; w] @ [(out, Cns int)])
        (object_of (T.NewInt (E.Int, k, y, called [y; out], called [a; k]))),
      "d(a, w, out) = new k {y: jump d.join0(y, out, w)}; \
       jump d.join0(a, k, w) | d.join0(x, r, w) = 41 ops; <r40|r>"
    ; "so is one that is invoked in a join of its frame and after it",
      reduced (object_of (T.NewInt (E.Int, k, y,
        large y w (fun last -> called [last; out]),
        T.If (test, T.Axiom (E.Int, a, k),
          T.If (test, T.Axiom (E.Int, b, k), called [b; out]))))),
      "join join(x, r) {41 ops; <r40|r>}; \
       join join(y) {41 ops; jump join(r40, out)}; \
       if {jump join(a)} else {if {jump join(b)} else {jump join(b, out)}}"
    ; "an object that is passed on stays",
      reduced (object_of
        (T.If (test, called [a; out], T.Jump (keep.path, [f])))),
      "new f {call(x, r): 41 ops; <r40|r>}; \
       if {f.call(a, out)} else {jump keep(f)}"
    ; "an object that is invoked in the methods of another stays",
      reduced (object_of (T.New (x, shape,
        [ (dot.name, [], [], called [a; out])
        ; (line.name, [], [n], called [n; out]) ],
        T.Jump (make.path, [c; x])))),
      "new f {call(x, r): 41 ops; <r40|r>}; \
       new x {dot(): f.call(a, out); line(n): f.call(n, out)}; \
       jump make(c, x)"
    ; "an object that is invoked once, in a join that methods jump to, stays",
      reduced (T.New (f, fn,
        [(call.name, [], [x; r], ops 2 x x (fun last ->
          T.Axiom (E.Int, last, r)))],
        rebuilt l1 (large a w (fun last -> called [last; out])))),
      "new f {call(x, r): 2 ops; <r1|r>}; \
       join join(z) {41 ops; f.call(r40, out)}; \
       new x {dot(): let z1 = dot(); jump join(z1); \
       line(n): let z2 = line(n); jump join(z2)}; jump make(c, x)"
    ; "a return is a join",
      reduced (T.New (k, lower, [(return.name, [], [p], large p w ret)],
        T.If (test, returned a, returned b))),
      "join join(p) {41 ops; <r40|out>}; if {jump join(a)} else {jump join(b)}"
    ; "a return that is also passed on stays, and is copied",
      reduced (T.New (k, lower, [(return.name, [], [p], large p w ret)],
        T.If (test, returned a, T.Jump (hand.path, [k])))),
      "new k {return(p): 41 ops; <r40|out>}; \
       if {41 ops; <r40|out>} else {jump hand(k)}"
    ; "a join in a method reads the arguments of the method",
      lifted "d" (ints [c; a; b] @ [(out, Cns int)])
        (T.New (x, shape,
          [ (dot.name, [], [], ret a)
          ; (line.name, [], [n], twice (large v n ret)) ],
          T.Jump (make.path, [c; x]))),
      "d(c, a, b, out) = new x {dot(): <a|out>; \
       line(n): if {jump d.join0(a, out, n)} else {jump d.join0(b, out, n)}}; \
       jump make(c, x) | d.join0(v, out, n) = 41 ops; <r40|out>"
    ; "and one after an operator reads its result",
      lifted "d" (ints [c; a; b] @ [(out, Cns int)])
        (T.Binop (E.Add, a, E.Variable b, m, twice (large v m ret))),
      "d(c, a, b, out) = 1 ops; if {jump d.join0(a, m, out)} else \
       {jump d.join0(b, m, out)} | d.join0(v, m, out) = 41 ops; <r40|out>"
    ; "a continuation of a destination is a join",
      lifted "e"
        ([(c, Prd int); (d1, Prd (Dest shape_typ)); (d2, Prd (Dest shape_typ))
         ; (s, Prd shape_typ); (a, Prd int); (w, Prd int); (out, Cns int)])
        (T.NewDest (k, d, shape_typ, T.Fill (d, s, shape_typ, large a w ret),
          T.If (test, T.AxiomDest (shape_typ, d1, k),
            T.AxiomDest (shape_typ, d2, k)))),
      "e(c, d1, d2, s, a, w, out) = if {jump e.join0(d1, s, a, w, out)} else \
       {jump e.join0(d2, s, a, w, out)} | \
       e.join0(d, s, a, w, out) = fill d s; 41 ops; <r40|out>"
    ; "a join that reads a value whose type has a variable is copied",
      lifted ~check:false "g"
        (ints [c; a; b] @ [(t, Prd open_typ); (out, Cns int)])
        (twice (large v v (fun last -> T.Jump (hold.path, [t; last; out])))),
      "g(c, a, b, t, out) = if {41 ops; jump hold(t, r40, out)} else \
       {41 ops; jump hold(t, r40, out)}"
    ; "so is a join with such a type inside",
      lifted ~check:false "g" (ints [c; a; b; w] @ [(out, Cns int)])
        (twice (T.Let (z1, { shape with type_args = [TVar (var "i")] },
          dot.name, [], large v w ret))),
      "g(c, a, b, w, out) = if {let z1 = dot(); 41 ops; <r40|out>} else \
       {let z1 = dot(); 41 ops; <r40|out>}"
    ; "a join that reads the value of an alloc of an int is copied",
      lifted ~check:false "h" (ints [c; a; b] @ [(out, Cns int)])
        (T.Alloc (bv, bd, int, twice (large v bv ret))),
      "h(c, a, b, out) = alloc bv bd; if {41 ops; <r40|out>} else \
       {41 ops; <r40|out>}"
    ; "so is one that reads the first field of a lack of an int",
      lifted ~check:false "h"
        (ints [c; a; b] @ [(lk, Prd lack_typ); (out, Cns int)])
        (T.Switch (lk, lack,
          [(mk.name, [], [bv; s], twice (large v bv ret))])),
      "h(c, a, b, lk, out) = switch lk {mk(bv, s): \
       if {41 ops; <r40|out>} else {41 ops; <r40|out>}}"
    ; "a join that such a value is passed to is copied",
      lifted ~check:false "h" (ints [c; b; w] @ [(out, Cns int)])
        (T.Alloc (bv, bd, int, T.NewInt (E.Int, k, v, large v w ret,
          T.If (test, T.Axiom (E.Int, bv, k), T.Axiom (E.Int, b, k))))),
      "h(c, b, w, out) = alloc bv bd; if {41 ops; <r40|out>} else \
       {41 ops; <r40|out>}"
    ; "the check accepts a join",
      (if accepted
            [{ path = path "d"
             ; term_params = ints [c; a; b; w] @ [(out, Cns int)]
             ; body = R.reduce_cmd (twice (large v w ret)) }]
       then "accepted" else "rejected"),
      "accepted"
    ; "the check rejects a jump with an argument too many",
      (if accepted
            [{ path = path "d"; term_params = ints [a; b] @ [(out, Cns int)]
             ; body = T.Join (l1, [(v, Prd int)], ret v, T.Jump (l1, [a; b])) }]
       then "accepted" else "rejected"),
      "rejected"
    ; "the check rejects a body that returns to a producer",
      (if accepted
            [{ path = path "d"; term_params = ints [a; b] @ [(out, Cns int)]
             ; body = T.Join (l1, [(v, Prd int)], T.Axiom (E.Int, v, b),
                 T.Jump (l1, [a])) }]
       then "accepted" else "rejected"),
      "rejected"
    ; "the machine runs a join, and the definition it becomes",
      run_main [{ path = path "main"; term_params = []; body = counted }]
      ^ " and " ^ run_main (definitions "main" [] counted)
      ^ " in " ^ string_of_int (List.length (definitions "main" [] counted)),
      "412 and 412 in 2"
    ] in
  let wrong = List.filter_map (fun (what, got, expected) ->
    Printf.printf "%s:\n  %s\n" what got;
    if got = expected then None else Some what) cases in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** What follows a bound result, or an int that an if gives, is made once:
    with one more of them in a row a program grows by about as much each
    time. It grew by a factor: every constructor, and every branch, had
    its copy of what follows. The sizes are instructions. *)
let run_growth_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let instructions (source: string) : int =
    let compiled =
      let* program = to_melcore [] [] source in
      let* checked = Pipe.MelcoreStage.type_check program in
      let* (decs, main, defs) = Pipe.lower checked in
      Pipe.EmitStage.compile Pipe.EmitStage.AARCH64 decs main defs in
    match compiled with
      Ok (code, _) -> List.length code
    | Error reports ->
        print_endline (render [] [] source reports);
        0 in
  let each count line =
    String.concat "" (List.init count (fun i -> line (i + 1))) in
  let results count = Printf.sprintf {|
data seq: type where
  { one: int -> seq
  ; two: int -> int -> seq
  ; three: int -> int -> int -> seq
  }

let same(s: seq)(n: int): seq =
  if(n == 0) then s else same(s)(n - 1)

let size(s: seq): int =
  match s with
  { one(a) => a
  ; two(a)(b) => a + b
  ; three(a)(b)(c) => a + b + c
  }

let chain(a0: seq)(n: int)(acc: int): int =
  if(n == 0) then acc + size(a0)
  else
%s    chain(a%d)(n - 1)(acc + n)

let main: int = chain(three(1)(2)(3))(3)(0)
|}
    (each count (fun i ->
      Printf.sprintf "    let a%d = same(a%d)(n) in\n" i (i - 1)))
    count in
  let ifs count = Printf.sprintf {|
let chain(a: int)(n: int)(acc: int): int =
  if(n == 0) then acc
  else
    let x0 = a in
%s    chain(a)(n - 1)(acc + x%d)

let main: int = chain(1)(3)(0)
|}
    (each count (fun i ->
      Printf.sprintf
        "    let x%d = if((a + %d) %% 2 == 0) then x%d + 1 else x%d * 2 in\n"
        i i (i - 1) (i - 1)))
    count in
  (* Each one after the third adds at most twice what the third added *)
  let grows_evenly what (source: int -> string) (most: int) : bool =
    let two = instructions (source 2) and three = instructions (source 3) in
    let all = instructions (source most) in
    Printf.printf "%s: %d instructions for 2, %d for 3, %d for %d\n" what
      two three all most;
    two > 0 && three > two && all > three
    && all - two <= 2 * (most - 2) * (three - two) in
  let wrong = List.filter_map (fun (what, source, most) ->
    if grows_evenly what source most then None else Some what)
    [ "results of three constructors, bound in a row", results, 5
    ; "ints from an if, in a row", ifs, 8 ] in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** Which method the code of a closure begins with, and the jumps that lie
    before it for the other methods: see Compile_aarch64, Methods *)
let run_methods_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let module C = Sequent.Compile_aarch64 in
  let source = {|
data shape: type where
  { dot: shape
  ; line: int -> shape
  ; box: int -> int -> int -> shape
  ; ring: int -> int -> shape
  }

data side: type where
  { left: int -> side
  ; right: int -> side
  }

let pick(n: int)(k: int): shape =
  if(n == 0) then
    if(k % 4 == 0) then dot
    else if(k % 4 == 1) then line(k)
    else if(k % 4 == 2) then box(k)(k + 1)(k + 2)
    else ring(k)(k * 2)
  else pick(n - 1)(k + 1)

let turn(n: int)(k: int): side =
  if(n == 0) then (if(k % 2 == 0) then left(k) else right(k))
  else turn(n - 1)(k + 1)

let size(n: int): int =
  match pick(n)(n) with
  { dot => 1
  ; line(a) => a
  ; box(a)(b)(c) => a + b + c
  ; ring(a)(b) => a * b
  }

let main: int =
  match turn(3)(1) with
  { left(a) => size(a)
  ; right(b) => size(b * 2)
  }
|} in
  let direct =
    let lowered =
      let* program = to_melcore [] [] source in
      let* checked = Pipe.MelcoreStage.type_check program in
      Pipe.lower checked in
    match lowered with
      Ok (_, main, defs) ->
        C.direct_methods
          (Axil.Checked.check_definitions (Path.add main.path main defs))
        |> List.map (fun (name, idx) -> (Path.name name, idx))
    | Error reports ->
        print_endline (render [] [] source reports);
        [] in
  let of_type name =
    match List.assoc_opt name direct with
      Some idx -> string_of_int idx | None -> "none" in
  let jumps direct present =
    String.concat " " (List.map (function ACode.B l -> l | _ -> "?")
      (C.method_table 7 ~direct present)) in
  let cases =
    [ "the constructor with the most arguments", of_type "shape", "2"
    ; "the first of two with as many", of_type "side", "0"
    ; "all methods, the direct one among them", jumps 2 [0; 1; 2; 3],
      "lab7b3 lab7b1 lab7b0"
    ; "a method is lacking", jumps 2 [3; 2], "lab7b3 lab7 lab7"
    ; "the direct method is lacking", jumps 1 [0; 2], "lab7b2 lab7b0"
    ; "only the direct method", jumps 2 [2], ""
    ; "two methods, the first direct", jumps 0 [0; 1], "lab7b1"
    ] in
  let wrong = List.filter_map (fun (what, got, expected) ->
    Printf.printf "%s: %s\n" what got;
    if got = expected then None else Some what) cases in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** Which store takes the block of a frame: for each method of the frames
    of a definition "closure", "data" or "none", in that order. See
    Compile_aarch64.taken_by. *)
let run_frame_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let module C = Sequent.Compile_aarch64 in
  let module K = Axil.Checked in
  let source = {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data tree: type where
  { leaf: tree
  ; node: tree -> tree -> tree
  }

let upto(n: int)(tail: list): list =
  if(n == 0) then tail else upto(n - 1)(cons(n)(tail))

let sum(xs: list)(total: int): int =
  match xs with
  { nil => total
  ; cons(x)(rest) => sum(rest)(total + x)
  }

let incr(xs: list)(d: int): list =
  match xs with
  { nil => nil
  ; cons(x)(rest) => cons(x + d)(incr(rest)(d))
  }

let make(d: int): tree =
  if(d == 0) then leaf else node(make(d - 1))(make(d - 1))

let size(t: tree): int =
  match t with
  { leaf => 1
  ; node(l)(r) => size(l) + size(r)
  }

let main: int = sum(incr(upto(3)(nil))(1))(0) + size(make(2))
|} in
  let lowered =
    let* program = to_melcore [] [] source in
    let* checked = Pipe.MelcoreStage.type_check program in
    Pipe.lower checked in
  let takers =
    match lowered with
      Error reports ->
        print_endline (render [] [] source reports);
        []
    | Ok (decs, main, defs) ->
        let show = function
            Some (C.Closure, _) -> "closure"
          | Some (C.Data, _) -> "data"
          | None -> "none" in
        let taker = C.taken_by ~threads:false decs C.Closure ~unique:true in
        let rec frames (cmd: K.checked_command) : string list =
          (match cmd with
            K.CNew { dec; captured_ctx; branches; _ }
            when captured_ctx <> []
                 && Axil.Terms.dec_linear decs dec ~producer:false ->
              List.map (fun (b: K.checked_branch) ->
                show (taker captured_ctx b.body)) branches
          | K.CNewInt { captured_ctx; branch_body; _ }
          | K.CNewDest { captured_ctx; branch_body; _ }
            when captured_ctx <> [] ->
              [show (taker captured_ctx branch_body)]
          | _ -> [])
          @ List.concat_map frames (C.inner cmd) in
        List.map (fun (path, (def: K.checked_definition)) ->
          (Path.name path,
           String.concat ", " (List.sort compare (frames def.body))))
          (Path.to_list
            (K.check_definitions (Path.add main.path main defs))) in
  let of_def name = Option.value (List.assoc_opt name takers) ~default:"?" in
  let cases =
    [ "a frame with an int: the cell that its method builds", of_def "incr",
      "data, none"
    (* The second frame is made in either method of the first one *)
    ; "frames with a tree, or a closure comes next", of_def "make",
      "closure, closure, none, none, none, none"
    ; "no data is built", of_def "size", "closure, none"
    ] in
  let wrong = List.filter_map (fun (what, got, expected) ->
    Printf.printf "%s: %s\n" what got;
    if got = expected then None else Some what) cases in
  (match wrong with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | what :: _ -> Printf.printf "FAIL ✗ (%s)\n" what);
  print_newline ()

(** What the checks without compiling report: [front] are the codes that
    the type check gives, [whole] those of all checks. Each report is also
    written as JSON and read back. *)
let run_check_test ?(libs=[]) ?(before=[]) ~name ~front ~whole
    (source: string) =
  print_header name libs before source;
  let (files, read) = sources libs before source in
  let text_of file = Result.to_option (read file) in
  let codes = List.map (fun (d: Diagnostic.t) -> d.code) in
  let early = Pipe.Check.front ~read files in
  let all = Pipe.Check.whole ~read files in
  let read_back (d: Diagnostic.t) =
    let json = Json.of_string
      (Json.to_string (Diagnostic.to_json ~source:text_of d)) in
    Json.string_of (Json.member "code" json) = Some d.code
    && Json.string_of (Json.member "rendered" json)
       = Some (Diagnostic.render ~source:text_of d)
    && Json.int_of (Json.member "line"
         (Json.member "first" (Json.member "span" json)))
       = Option.map (fun (s: Diagnostic.span) -> s.first.line) d.span in
  let printed = render libs before source all in
  if codes early <> front then
    Printf.printf "FAIL ✗ (expected the type check to report [%s]):\n%s\n"
      (String.concat ", " front) (render libs before source early)
  else if codes all <> whole then
    Printf.printf "FAIL ✗ (expected all checks to report [%s]):\n%s\n"
      (String.concat ", " whole) printed
  else if not (List.for_all read_back all) then
    Printf.printf "FAIL ✗ (a report is not read back from its JSON):\n%s\n"
      printed
  else begin
    Printf.printf "PASS ✓\n%s\n" printed;
    incr pass_count
  end;
  print_newline ()

(** JSON text is read as the value it is, and a value is written as text
    that is read as that value *)
let run_json_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let text = "{\"a\": [1, -2.5, true, null], \"o\": {},\n \
    \"s\": \"\\u00e9\\ud83d\\ude00 \\\"q\\\"\\n\\\\\"}" in
  let expected = Json.Object
    [ ("a", Json.List [Json.Int 1; Json.Float (-2.5); Json.Bool true; Json.Null])
    ; ("o", Json.Object [])
    ; ("s", Json.String "é😀 \"q\"\n\\") ] in
  let read text = try Some (Json.of_string text) with Json.Malformed _ -> None in
  let again = Option.bind (read text) (fun json -> read (Json.to_string json)) in
  if read text = Some expected && again = Some expected
     && read "{\"a\": }" = None && read "[1, 2] 3" = None then begin
    Printf.printf "PASS ✓\n";
    incr pass_count
  end else
    Printf.printf "FAIL ✗: %s\n"
      (match read text with Some json -> Json.to_string json | None -> "not read");
  print_newline ()

(** A session with the language server: what it publishes for the
    documents that an editor opens, changes and closes. The files are
    /w/lib.mc, which every program begins with, and /w/part.mc, which it
    includes. *)
let run_server_test ~name =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  let module Server = Sequent.Language_server in
  let disk = function
      "/w/lib.mc" ->
        Ok "include Part\n\nlet triple(n: int): int = twice(n) + n\n"
    | "/w/part.mc" -> Ok "let twice(n: int): int = n + n\n"
    | file -> Error (file ^ ": No such file") in
  let message (meth: string) (fields: (string * Json.t) list) =
    Json.Object
      ([("jsonrpc", Json.String "2.0"); ("method", Json.String meth)]
       @ fields) in
  let send state (meth: string) (fields: (string * Json.t) list) =
    let (state, answers) = Server.handle state (message meth fields) in
    let (state, reports) = Server.check state ~disk in
    (state, answers @ reports) in
  let document ?text (uri: string) =
    ("textDocument", Json.Object (("uri", Json.String uri)
      :: (match text with
           Some text -> [("text", Json.String text)] | None -> []))) in
  (* What is published for a file: per report its code, where it begins
    and where it ends *)
  let published (messages: Json.t list) (uri: string) =
    List.find_map (fun message ->
      let params = Json.member "params" message in
      if Json.string_of (Json.member "uri" params) = Some uri then
        Some (List.map (fun d ->
          let at edge name = Option.get (Json.int_of (Json.member name
            (Json.member edge (Json.member "range" d)))) in
          (Option.get (Json.string_of (Json.member "code" d)),
           (at "start" "line", at "start" "character"),
           (at "end" "line", at "end" "character"))
        ) (Json.list_of (Json.member "diagnostics" params)))
      else None) messages in
  let main = "file:///w/main%20prog.mc" in
  let part = "file:///w/part.mc" in
  let lib = "file:///w/lib.mc" in
  let state = Server.start ~root:"/elsewhere" [] in
  let (state, initialized) = send state "initialize"
    [ ("id", Json.Int 1)
    ; ("params", Json.Object
        [ ("rootUri", Json.String "file:///w")
        ; ("initializationOptions", Json.Object
            [("libraries", Json.List [Json.String "lib.mc"])]) ]) ] in
  (* A name that is not bound, after a character that takes two units *)
  let (state, opened) = send state "textDocument/didOpen" [("params",
    Json.Object [document main
      ~text:"let main: int = (* é😀 *) triple(tru)\n"])] in
  (* The text is that of the last change *)
  let (state, changed) = send state "textDocument/didChange" [("params",
    Json.Object
      [ document main
      ; ("contentChanges", Json.List
          [ Json.Object [("text", Json.String "let main: int = triple(tr)\n")]
          ; Json.Object [("text", Json.String "let main: int = triple(2)\n")]
          ]) ])] in
  (* A file of the library is checked with the library, not after it *)
  let (state, library) = send state "textDocument/didOpen" [("params",
    Json.Object [document part
      ~text:"let twice(n: int): bool = n + n\n"])] in
  let (state, closed) = send state "textDocument/didClose"
    [("params", Json.Object [document part])] in
  let gone = not (List.mem_assoc "/w/part.mc" state.documents) in
  (* Once the file is right again, what it broke has no report either *)
  let (state, _) = send state "textDocument/didOpen" [("params",
    Json.Object [document part
      ~text:"let twice(n: int): bool = n + n\n"])] in
  let (state, fixed) = send state "textDocument/didChange" [("params",
    Json.Object
      [ document part
      ; ("contentChanges", Json.List [Json.Object
          [("text", Json.String "let twice(n: int): int = n + n\n")]]) ])] in
  (* The end of the text has no width: the place is given one *)
  let (state, at_end) = send state "textDocument/didChange" [("params",
    Json.Object
      [ document main
      ; ("contentChanges", Json.List [Json.Object
          [("text", Json.String "let main: int =\n")]]) ])] in
  let (state, at_line_end) = send state "textDocument/didChange" [("params",
    Json.Object
      [ document main
      ; ("contentChanges", Json.List [Json.Object
          [("text", Json.String "let main: int = (* 😀 *)")]]) ])] in
  (* What only all checks find is reported when a document is opened or
    saved, not while it is changed. A change that comes with a save is
    checked as far as the save asks. *)
  let growing =
    "data box: type -> type where { wrap: {a} a -> box(a) }\n\n\
     let depth{a}(x: a)(n: int): int =\n  \
     if(n == 0) then 0 else depth{box(a)}(wrap{a}(x))(n - 1)\n\n\
     let main: int = depth{int}(0)(3)\n" in
  let change_to_growing = [("params", Json.Object
    [ document main
    ; ("contentChanges", Json.List [Json.Object
        [("text", Json.String growing)]]) ])] in
  let save = [("params", Json.Object [document main])] in
  let (state, while_changed) =
    send state "textDocument/didChange" change_to_growing in
  let (state, saved) = send state "textDocument/didSave" save in
  let (state, _) =
    Server.handle state (message "textDocument/didSave" save) in
  let (state, save_and_change) =
    send state "textDocument/didChange" change_to_growing in
  let other = "file:///w/other.mc" in
  let (state, opened_growing) = send state "textDocument/didOpen"
    [("params", Json.Object [document other ~text:growing])] in
  (* The libraries that the server starts with are relative to its root *)
  let (_, started) =
    send (Server.start ~root:"/w" ["lib.mc"]) "textDocument/didOpen"
      [("params", Json.Object
        [document main ~text:"let main: int = triple(2)\n"])] in
  (* A library that cannot be read is reported at the start of the
    document *)
  let (_, no_library) =
    send (Server.start ~root:"/w" ["missing.mc"]) "textDocument/didOpen"
      [("params", Json.Object [document main ~text:"let main: int = 1\n"])] in
  let (state, unknown) = send state "textDocument/hover"
    [("id", Json.Int 2); ("params", Json.Object [])] in
  let (state, shutdown) = send state "shutdown" [("id", Json.Int 3)] in
  let checks =
    [ ("initialize", (match initialized with
        [answer] ->
          Json.member "id" answer = Json.Int 1
          && Json.member "change" (Json.member "textDocumentSync"
               (Json.member "capabilities" (Json.member "result" answer)))
             = Json.Int 1
      | _ -> false))
    ; ("open", published opened main = Some [("E0201", (0, 33), (0, 36))])
    ; ("change", published changed main = Some [])
    ; ("library file",
       published library part = Some [("E0308", (0, 26), (0, 31))]
       && published library lib = Some [("E0308", (2, 26), (2, 34))])
    ; ("close", published closed part = Some []
                && published closed lib = Some [] && gone)
    ; ("fixed library file", published fixed part = Some []
                             && published fixed lib = Some [])
    ; ("end of the text",
       published at_end main = Some [("E0110", (1, 0), (1, 1))]
       && published at_line_end main = Some [("E0110", (0, 23), (0, 24))])
    ; ("depth of the check",
       published while_changed main = Some []
       && published saved main = Some [("E0710", (2, 4), (2, 9))]
       && published save_and_change main = Some [("E0710", (2, 4), (2, 9))]
       && published opened_growing other = Some [("E0710", (2, 4), (2, 9))])
    ; ("libraries at the start", published started main = Some [])
    ; ("library that cannot be read",
       published no_library main = Some [("E0121", (0, 0), (0, 1))])
    ; ("unknown request", (match unknown with
        [answer] ->
          Json.member "code" (Json.member "error" answer) = Json.Int (-32601)
      | _ -> false))
    ; ("shutdown", state.shutdown && List.length shutdown = 1
                   && Server.is_exit (Json.Object
                        [("method", Json.String "exit")]))
    ] in
  (match List.filter (fun (_, ok) -> not ok) checks with
    [] ->
      Printf.printf "PASS ✓\n";
      incr pass_count
  | failed ->
      Printf.printf "FAIL ✗ (%s)\n%s\n"
        (String.concat ", " (List.map fst failed))
        (String.concat "\n" (List.map Json.to_string
          (opened @ changed @ library @ closed @ fixed @ at_end
           @ at_line_end @ while_changed @ saved @ save_and_change
           @ opened_growing @ started @ no_library))));
  print_newline ()

let print_summary () =
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Results: %d/%d tests passed\n" !pass_count !test_count;
  print_endline "════════════════════════════════════════════════════════════════"
