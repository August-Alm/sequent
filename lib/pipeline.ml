(**
  module: Pipeline
  description: Main compilation pipeline for the Melcore language.
*)

let ( let* ) = Result.bind

module Diagnostic = Common.Diagnostic

(* What a stage gives: its result, or what is wrong *)
type 'a checked = ('a, Diagnostic.t list) result

(* A stage reports the errors of the program. Whatever else it raises is a
  fault of the compiler. *)
let stage (name: string) (run: unit -> 'a) : 'a checked =
  try Ok (run ()) with
    Diagnostic.Error reports -> Error reports
  | e -> Error [Diagnostic.internal ~stage:name (Printexc.to_string e)]

(* Where the definitions of a program are in the source. The stages after
  Melcore derive definitions from them, under paths below theirs: what
  goes wrong with one of those is reported at the definition it is from. *)
module Origins = struct
  open Common.Identifiers

  type t = Melcore.Terms.origin Path.tbl

  let none : t = Path.emptytbl

  let of_definitions (defs: Melcore.Terms.typed_definitions) : t =
    Path.to_list defs
    |> List.filter_map (fun (path, (def: Melcore.Terms.typed_term_def)) ->
         Option.map (fun origin -> (path, origin)) def.origin)
    |> Path.of_list

  (* The origin of the definition at a path, or of the one that it is
    derived from *)
  let rec find (origins: t) (path: Path.t) : Melcore.Terms.origin option =
    match Path.find_opt path origins with
      Some origin -> Some origin
    | None ->
        Option.bind (Path.split path) (fun (parent, _) -> find origins parent)

  (* A fault of a stage on the definition at a path: it is at the
    definition of the source, and says what that was compiled as *)
  let fault (origins: t) ~(stage: string) (path: Path.t) (message: string)
      : Diagnostic.t =
    match find origins path with
      Some origin ->
        Diagnostic.internal ~stage ~span:origin.name_at
          ~definition:origin.shown
          ~notes:(if Path.name path = origin.shown then []
                  else ["while compiling it as " ^ Path.name path])
          message
    | None -> Diagnostic.internal ~stage ~definition:(Path.name path) message
end

(* What a stage does for one definition: a fault is reported with it *)
let for_definition ?(origins = Origins.none) (name: string)
    (path: Common.Identifiers.Path.t) (run: unit -> 'a) : 'a =
  try run () with
    Diagnostic.Error _ as e -> raise e
  | e ->
      raise (Diagnostic.Error
        [Origins.fault origins ~stage:name path (Printexc.to_string e)])

(* The checks after Melcore check the compiler: the program was accepted *)
let check_all ?(origins = Origins.none) (name: string)
    (check: 'def -> ('def, 'e) result)
    (show: 'e -> string) (defs: (Common.Identifiers.Path.t * 'def) list)
    : (Common.Identifiers.Path.t * 'def) list checked =
  List.fold_left (fun acc (path, def) ->
    let* checked = acc in
    match check def with
      Ok def -> Ok ((path, def) :: checked)
    | Error e -> Error [Origins.fault origins ~stage:name path (show e)]
  ) (Ok []) defs
  |> Result.map List.rev

(* The entry point is the definition main of the program itself, not of a
  module in it *)
let is_main (p: Common.Identifiers.Path.t) : bool =
  match Common.Identifiers.Path.as_ident p with
    Some id -> Common.Identifiers.Ident.name id = "main" | None -> false

module LangStage = struct

  open Lang.Syntax

  (* file names the text in the places of what is parsed *)
  let parse_string ?file (input: string) : ast_defs checked =
    stage "Parse" (fun () -> Lang.Parse.parse_defs_string ?file input)

  (* A program is its files, in their order *)
  let desugar (files: ast_defs list) : Melcore.Module_lang.program checked =
    stage "Desugar" (fun () -> Desugar.desugar files)

  (* The file that include M names: m.mc, next to the file that includes *)
  let included_file (from: string) (name: string) : string =
    Filename.concat (Filename.dirname from)
      (String.uncapitalize_ascii name ^ ".mc")

  (* The items of a file, with those of the files that it includes. read
    gives the content of a file; including are the files being read. What
    is wrong with an included file that has no place is at the include. *)
  let rec load ~(read: string -> (string, string) result)
      (including: string list) (file: string) : ast_defs checked =
    let rec items_of = function
        [] -> Ok []
      | item :: rest ->
          let* item = item_of item in
          let* rest = items_of rest in
          Ok (item :: rest)
    and item_of (item: ast_item) =
      match item.node with
        AST_Include (name, _) ->
          let* items = Result.map_error
            (List.map (Diagnostic.locate item.span))
            (load ~read (file :: including) (included_file file name)) in
          Ok { item with node = AST_Include (name, items) }
      | AST_Module (name, m) ->
          let* m = module_of m in
          Ok { item with node = AST_Module (name, m) }
      | AST_Type _ | AST_Term _ | AST_Signature _ | AST_Open _ -> Ok item
    and module_of = function
        AST_Struct items ->
          let* items = items_of items in
          Ok (AST_Struct items)
      | AST_Seal (m, s) ->
          let* m = module_of m in
          Ok (AST_Seal (m, s))
      | AST_Functor (x, s, body) ->
          let* body = module_of body in
          Ok (AST_Functor (x, s, body))
      | AST_Apply (m, arg) ->
          let* m = module_of m in
          Ok (AST_Apply (m, arg))
      | AST_ModPath _ as m -> Ok m
    in
    if List.mem file including then
      Error [Diagnostic.make ~code:"E0120" (file ^ " includes itself")]
    else
      let* input = Result.map_error (fun msg ->
        [Diagnostic.make ~code:"E0121" ("Cannot read " ^ msg)]
      ) (read file) in
      let* items = parse_string ~file input in
      items_of items

  (* The program of the files of these names *)
  let files_to_melcore ~(read: string -> (string, string) result)
      (files: string list) =
    let rec load_all = function
        [] -> Ok []
      | file :: rest ->
          let* ast = load ~read [] file in
          let* rest = load_all rest in
          Ok (ast :: rest)
    in
    let* asts = load_all files in
    desugar asts

end

module MelcoreStage = struct

  open Common.Identifiers
  module MTypes = Melcore.Types.MelcoreTypes
  module MTerms = Melcore.Terms
  module CTypes = Core.Types.CoreTypes
  module CTerms = Core.Terms

  (* Checks the program with its modules, and gives its types and
    definitions under their paths *)
  let type_check (program: Melcore.Module_lang.program)
      : (MTypes.dec list * MTerms.typed_definitions) checked =
    stage "Type check" (fun () -> Melcore.Module_lang.check program)

  (* Without the definitions that main does not reach. They are checked
    before, and not compiled. A program without main is left as it is. *)
  let prune (defs: MTerms.typed_definitions) : MTerms.typed_definitions =
    match List.find_opt (fun (p, _) -> is_main p) (Path.to_list defs) with
      Some (main, _) -> Melcore.Reachable.keep [main] defs
    | None -> defs

  (* Calls of small definitions are replaced by their bodies. What main no
    longer reaches after that is dropped. *)
  let inline (defs: MTerms.typed_definitions) : MTerms.typed_definitions =
    prune (Melcore.Inline.definitions defs)
    
  (* Normal forms, and then functions with all their parameters: see
    Melcore.Arity. The entry point keeps the parameters it is run with. *)
  let normalize (defs: MTerms.typed_definitions)
      : MTerms.typed_definitions =
    Path.to_list defs
    |> List.map (fun (p, def) -> (p, MTerms.normalize_def def))
    |> Path.of_list
    |> Melcore.Arity.definitions ~fixed:is_main
  
  let encode ?origins (decs: MTypes.dec list) (defs: MTerms.typed_definitions)
      : (CTypes.context * CTerms.definition Path.tbl) checked =
    stage "Encode" (fun () ->
      let ctx = Encode.make_encode_ctx ~defs decs in
      let encoded = List.map (fun (path, def) ->
        (path, for_definition ?origins "Encode" path (fun () ->
          Encode.encode_term_def ctx def))) (Path.to_list defs) in
      (ctx.types, Path.of_list encoded))

end
    
module CoreStage = struct

  open Common.Identifiers
  module CTypes = Core.Types.CoreTypes
  module CTerms = Core.Terms
  module Mono = Core.Mono
  module FTypes = Focused.Types.FocusedTypes
  module FTerms = Focused.Terms
  module FReturn = Focused.Return

  let type_check ?origins (types_ctx: CTypes.context)
      (defs: CTerms.definition Path.tbl)
      : (CTypes.context * CTerms.definition Path.tbl) checked =
    let ctx = CTerms.make_tc_context types_ctx.decs defs in
    let* checked = check_all ?origins "Core check" (CTerms.check_def ctx)
      Core.Printing.check_error_to_string (Path.to_list defs) in
    Ok (types_ctx, Path.of_list checked)

  (* A definition whose type arguments grow with every call has no last
    instance: that is an error of the program, found only here. It is
    reported at the definition whose body has the use that grows. *)
  let monomorphize ?(origins = Origins.none) (types_ctx: CTypes.context)
      (defs: CTerms.definition Path.tbl) : Mono.mono_result checked =
    match List.find_opt (fun (p, _) -> is_main p) (Path.to_list defs) with
      None ->
        Error [Diagnostic.make ~code:"E0720"
          "The program has no definition main"]
    | Some (_, main) ->
      let defs = Path.filter (fun p _ -> not (is_main p)) defs in
      match stage "Monomorphize" (fun () ->
        Mono.monomorphize { main = main; defs = defs; types = types_ctx })
      with
        Error reports -> Error reports
      | Ok (Ok mono_defs) -> Ok mono_defs
      | Ok (Error (Mono.GrowingCycle { cycle; within })) ->
          let origin = Origins.find origins within in
          let shown = match origin with
              Some origin -> origin.shown | None -> Path.name within in
          Error [Diagnostic.make ~code:"E0710" ~definition:shown
            ?span:(Option.map (fun (o: Melcore.Terms.origin) -> o.name_at)
              origin)
            ~notes:
              [ "a definition is compiled once for each type it is used \
                 at; here a type argument grows with every round, so there \
                 is no last one"
              ; "the cycle, as name[index of the type parameter]: " ^
                String.concat " → " (List.map (fun (p, i) ->
                  Path.name p ^ "[" ^ string_of_int i ^ "]") cycle) ]
            ("`" ^ shown ^ "` cannot be monomorphized: a type argument in \
              it grows without end")]
      | Ok (Error e) ->
          Error [Diagnostic.internal ~stage:"Monomorphize"
            (Core.Printing.mono_error_to_string e)]
  
  let focus ?origins (types_ctx: CTypes.context) (mono_defs: Mono.mono_result)
      : (FTypes.dec Path.tbl * FTerms.definition * FTerms.definition Path.tbl) checked =
    stage "Focus" (fun () ->
      let decs_with_new =
        List.fold_left (fun acc (dec: CTypes.dec) ->
          Path.add dec.name dec acc
        ) types_ctx.decs mono_defs.new_declarations
      in
      let focused_decs = Focus.focus_decs decs_with_new in
      let translate = mono_defs.translate in
      let focus_def (def: CTerms.definition) =
        for_definition ?origins "Focus" def.path (fun () ->
          Focus.focus_def ~translate decs_with_new def) in
      let focused_main = focus_def mono_defs.main in
      let closed_main = FReturn.close_main focused_main in
      let focused_defs =
        List.fold_left (fun acc (def: CTerms.definition) ->
          let focused_def = focus_def def in
          Path.add focused_def.path focused_def acc
        ) Path.emptytbl mono_defs.definitions in
      (focused_decs, closed_main, focused_defs))
end


module FocusedStage = struct

  open Common.Identifiers
  module FTypes = Focused.Types.FocusedTypes
  module FTerms = Focused.Terms
  module FMachine = Focused.Semantics
  module FReduce = Focused.Reduce

  (* The joins that the reduction leaves are definitions after it *)
  let reduce (main: FTerms.definition) (defs: FTerms.definition Path.tbl)
      : (FTerms.definition * FTerms.definition Path.tbl) =
    let fuse = Focused.Branch.fuse_def in
    let lifted (def: FTerms.definition) =
      List.map fuse (Focused.Lift.lift_def (FReduce.reduce_def def)) in
    let add table (def: FTerms.definition) = Path.add def.path def table in
    match lifted main with
      [] -> assert false
    | main :: joins ->
        let defs = List.concat_map (fun (_, def) -> lifted def)
          (Path.to_list defs) in
        (main, List.fold_left add Path.emptytbl (List.rev (defs @ joins)))

  let type_check ?origins (decs: FTypes.dec Path.tbl) (main: FTerms.definition)
      (defs: FTerms.definition Path.tbl)
      : FTerms.definition Path.tbl checked =
    let ctx = FTerms.make_tc_context decs defs in
    let* checked = check_all ?origins "Focused check" (FTerms.check_def ctx)
      Focused.Printing.check_error_to_string
      (Path.to_list (Path.add main.path main defs)) in
    Ok (Path.of_list checked)

  (** Returns the final command, environment, and step count *)
  let eval ?(trace=false) (main: FTerms.definition) (defs: FTerms.definition Path.tbl)
      : (FTerms.command * FMachine.env * int, string) result =
    try
      let env = { FMachine.empty_env with defs = defs } in
      let ((cmd, env), steps) = FMachine.run ~trace (main.body, env) in
      Ok (cmd, env, steps)
    with e ->
      Error (Printf.sprintf "Evaluation error: %s" (Printexc.to_string e))

end


module AxilStage = struct

  open Common.Identifiers
  module FTypes = Focused.Types.FocusedTypes
  module FTerms = Focused.Terms
  module ATypes = Axil.Types.AxilTypes
  module ATerms = Axil.Terms
  module AMachine = Axil.Semantics

  let linearize ?origins (decs: FTypes.dec Path.tbl) (main: FTerms.definition) 
      (defs: FTerms.definition Path.tbl)
      : (ATypes.dec Path.tbl * ATerms.definition * ATerms.definition Path.tbl) checked =
    stage "Linearize" (fun () ->
      let linearize_def (def: FTerms.definition) =
        for_definition ?origins "Linearize" def.path (fun () ->
          Linearize.linearize_def def) in
      let axil_decs = Linearize.convert_decs decs in
      let axil_main = linearize_def main in
      let axil_defs = Path.map_tbl linearize_def defs in
      (axil_decs, axil_main, axil_defs))

  let type_check ?origins (decs: ATypes.dec Path.tbl) (main: ATerms.definition)
      (defs: ATerms.definition Path.tbl)
      : ATerms.definition Path.tbl checked =
    let ctx = ATerms.make_tc_context decs defs in
    let* checked = check_all ?origins "Axil check" (ATerms.check_def ctx)
      Axil.Printing.check_error_to_string
      (Path.to_list (Path.add main.path main defs)) in
    Ok (Path.of_list checked)

  (** Returns the final command, environment, and step count *)
  let eval ?(trace=false) ?(max_steps=5000) (main: ATerms.definition) (defs: ATerms.definition Path.tbl)
      : (ATerms.command * AMachine.env * int, string) result =
    try
      let env = { AMachine.empty_env with defs = defs } in
      let ((cmd, env), steps) = AMachine.run ~trace ~max_steps (main.body, env) in
      Ok (cmd, env, steps)
    with e ->
      Error (Printf.sprintf "Evaluation error: %s" (Printexc.to_string e))

end

module EmitStage = struct

  open Common.Identifiers
  module ATm = Axil.Terms
  module ATypes = Axil.Types.AxilTypes
  module ACode = Aarch64.Code
  module AMachine = Aarch64.Semantics
  
  type architecture = AARCH64

  (** Compile Axil to assembly code list. The declarations are those of
      the Axil check. threaded: see Compile_aarch64.compile_checked. *)
  let compile ?threaded (target: architecture) (decs: ATypes.dec Path.tbl)
      (main: ATm.definition) (defs: ATm.definition Path.tbl)
      : (ACode.code * int) checked =
    match target with
      AARCH64 ->
        stage "Emit" (fun () ->
          Compile_aarch64.compile ?threaded decs main defs)

  (** Compile Axil to assembly string *)
  let compile_to_string
      (target: architecture) 
      (name: string) (decs: ATypes.dec Path.tbl)
      (main: ATm.definition) (defs: ATm.definition Path.tbl)
      : string checked =
    match target with
      AARCH64 ->
        stage "Emit" (fun () ->
          Compile_aarch64.compile_to_string name decs main defs)

  (** Evaluate compiled assembly using abstract machine semantics: the
      result, what the program wrote to the outputs, and its files. It is
      run with the arguments. *)
  let eval ?(trace=false) ?(max_steps=500) ?arguments (code: ACode.code)
      : (int * string * (string * string) list, string) result =
    try
      if trace then begin
        let st = AMachine.initial ?arguments code in
        AMachine.trace ~max_steps st;
        Ok (AMachine.run_and_get_result ~max_steps ?arguments code)
      end else
        Ok (AMachine.run_and_get_result ~max_steps ?arguments code)
    with e ->
      Error (Printf.sprintf "Assembly evaluation error: %s" (Printexc.to_string e))

end

(* A checked program through the stages after Melcore, up to the last
  check: the declarations, main and the definitions that the assembly is
  made from *)
let lower ((decs, typed_defs):
      Melcore.Types.MelcoreTypes.dec list * Melcore.Terms.typed_definitions)
    : (Axil.Types.AxilTypes.dec Common.Identifiers.Path.tbl
       * Axil.Terms.definition
       * Axil.Terms.definition Common.Identifiers.Path.tbl) checked =
  let origins = Origins.of_definitions typed_defs in
  let typed_defs = MelcoreStage.prune typed_defs in
  let typed_defs = MelcoreStage.inline typed_defs in
  let norm_defs = MelcoreStage.normalize typed_defs in
  let* (types_ctx, core_defs) = MelcoreStage.encode ~origins decs norm_defs in
  let* (types_ctx, core_defs) =
    CoreStage.type_check ~origins types_ctx core_defs in
  let* mono_result = CoreStage.monomorphize ~origins types_ctx core_defs in
  let* (focused_decs, focused_main, focused_defs) =
    CoreStage.focus ~origins types_ctx mono_result in
  let (reduced_main, reduced_defs) =
    FocusedStage.reduce focused_main focused_defs in
  let* _ =
    FocusedStage.type_check ~origins focused_decs reduced_main reduced_defs in
  let* (axil_decs, axil_main, axil_defs) =
    AxilStage.linearize ~origins focused_decs reduced_main reduced_defs in
  let* _ = AxilStage.type_check ~origins axil_decs axil_main axil_defs in
  Ok (axil_decs, axil_main, axil_defs)

(* What is wrong with a program, without compiling it *)
module Check = struct

  let reports (result: 'a checked) : Diagnostic.t list =
    match result with Ok _ -> [] | Error reports -> reports

  (* As far as the definitions and modules tell. No stage after the type
    check runs: this is what an editor asks for while a program is written. *)
  let front ~(read: string -> (string, string) result) (files: string list)
      : Diagnostic.t list =
    reports (
      let* program = LangStage.files_to_melcore ~read files in
      MelcoreStage.type_check program)

  (* Also what only shows when the program is laid out for its main, such
    as a definition that cannot be monomorphized. Files without a main have
    no such errors. *)
  let whole ~(read: string -> (string, string) result) (files: string list)
      : Diagnostic.t list =
    reports (
      let* program = LangStage.files_to_melcore ~read files in
      let* (decs, typed_defs) = MelcoreStage.type_check program in
      if List.exists (fun (p, _) -> is_main p)
           (Common.Identifiers.Path.to_list typed_defs)
      then Result.map ignore (lower (decs, typed_defs))
      else Ok ())
end