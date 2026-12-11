(**
  module: Pipeline
  description: Main compilation pipeline for the Melcore language.
*)

let ( let* ) = Result.bind

(* The entry point is the definition main of the program itself, not of a
  module in it *)
let is_main (p: Common.Identifiers.Path.t) : bool =
  match Common.Identifiers.Path.as_ident p with
    Some id -> Common.Identifiers.Ident.name id = "main" | None -> false

module LangStage = struct

  open Lang.Syntax

  let parse_string (input: string) : (ast_defs, string) result =
    try Ok (Lang.Parse.parse_defs_string input)
    with e ->  Error (Printf.sprintf "Parse error: %s" (Printexc.to_string e))

  (* A program is its files, in their order *)
  let desugar (files: ast_defs list)
      : (Melcore.Module_lang.program, string) result =
    try Ok (Desugar.desugar files)
    with e ->
      Error (Printf.sprintf "Desugar error: %s" (Printexc.to_string e))

  (* The file that include M names: m.mc, next to the file that includes *)
  let included_file (from: string) (name: string) : string =
    Filename.concat (Filename.dirname from)
      (String.uncapitalize_ascii name ^ ".mc")

  (* The items of a file, with those of the files that it includes. read
    gives the content of a file; including are the files being read. *)
  let rec load ~(read: string -> (string, string) result)
      (including: string list) (file: string) : (ast_defs, string) result =
    let in_file = Result.map_error (fun msg -> file ^ ": " ^ msg) in
    let rec items_of = function
        [] -> Ok []
      | item :: rest ->
          let* item = item_of item in
          let* rest = items_of rest in
          Ok (item :: rest)
    and item_of = function
        AST_Include (name, _) ->
          let* items = in_file (Result.map_error (fun msg ->
            "include " ^ name ^ ": " ^ msg
          ) (load ~read (file :: including) (included_file file name))) in
          Ok (AST_Include (name, items))
      | AST_Module (name, m) ->
          let* m = module_of m in
          Ok (AST_Module (name, m))
      | (AST_Type _ | AST_Term _ | AST_Signature _ | AST_Open _) as item ->
          Ok item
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
    if List.mem file including then Error (file ^ " includes itself")
    else
      let* input = read file in
      let* items = in_file (parse_string input) in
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
      : ((MTypes.dec list * MTerms.typed_definitions), string) result =
    try Ok (Melcore.Module_lang.check program)
    with Modules.Syntax.Error msg -> Error msg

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
  
  let encode (decs: MTypes.dec list) (defs: MTerms.typed_definitions)
      : (CTypes.context * CTerms.definition Path.tbl, string) result =
    let ctx = Encode.make_encode_ctx ~defs decs in 
    try
      defs
      |> Path.map_tbl (Encode.encode_term_def ctx)
      |> (fun encs -> Ok (ctx.types, encs))
    with e ->
      let bt = Printexc.get_backtrace () in
      Error (Printf.sprintf "Encoding error: %s\n%s" (Printexc.to_string e) bt)

end
    
module CoreStage = struct

  open Common.Identifiers
  module CTypes = Core.Types.CoreTypes
  module CTerms = Core.Terms
  module Mono = Core.Mono
  module FTypes = Focused.Types.FocusedTypes
  module FTerms = Focused.Terms
  module FReturn = Focused.Return

  let type_check (types_ctx: CTypes.context) (defs: CTerms.definition Path.tbl)
      : (CTypes.context * CTerms.definition Path.tbl, string) result =
    let ctx = CTerms.make_tc_context types_ctx.decs defs in
    Path.to_list defs
    |> List.fold_left (fun acc (path, def) ->
      match acc with
        Error _ -> acc  (* Short-circuit on first error *)
      | Ok acc_defs ->
        (match CTerms.check_def ctx def with
          Ok tdef -> Ok ((path, tdef) :: acc_defs)
        | Error e ->
            let msg = "Type error in " ^ Path.name path ^ ":\n" ^
            (Core.Printing.check_error_to_string e) in
            Error msg)
    ) (Ok [])
    (* Reverse to maintain original order *)
    |> function
        Error msg -> Error msg
      | Ok lst -> Ok (types_ctx, Path.of_list (List.rev lst))

  let monomorphize (types_ctx: CTypes.context) (defs: CTerms.definition Path.tbl)
      : (Mono.mono_result, string) result =
    match List.find_opt (fun (p, _) -> is_main p) (Path.to_list defs) with
      None -> Error "Monomorphization error: no main function found"
    | Some (_, main) ->
      let defs = Path.filter (fun p _ -> not (is_main p)) defs in
      match Mono.monomorphize { main = main; defs = defs; types = types_ctx } with
        Error e -> Error ("Monomorphization error:" ^ Core.Printing.mono_error_to_string e)
      | Ok mono_defs -> Ok mono_defs
  
  let focus (types_ctx: CTypes.context) (mono_defs: Mono.mono_result)
      : (FTypes.dec Path.tbl * FTerms.definition * FTerms.definition Path.tbl, string) result =
    try
      let decs_with_new =
        List.fold_left (fun acc (dec: CTypes.dec) ->
          Path.add dec.name dec acc
        ) types_ctx.decs mono_defs.new_declarations
      in
      let focused_decs = Focus.focus_decs decs_with_new in
      let translate = mono_defs.translate in
      let focused_main =
        Focus.focus_def ~translate decs_with_new mono_defs.main in
      let closed_main = FReturn.close_main focused_main in
      let focused_defs =
        List.fold_left (fun acc (def: CTerms.definition) ->
          let focused_def = Focus.focus_def ~translate decs_with_new def in
          Path.add focused_def.path focused_def acc
        ) Path.emptytbl mono_defs.definitions in
      Ok (focused_decs, closed_main, focused_defs)
    with e ->
      Error (Printf.sprintf "Focusing error: %s" (Printexc.to_string e))
end


module FocusedStage = struct

  open Common.Identifiers
  module FTypes = Focused.Types.FocusedTypes
  module FTerms = Focused.Terms
  module FMachine = Focused.Semantics
  module FReduce = Focused.Reduce

  let reduce (main: FTerms.definition) (defs: FTerms.definition Path.tbl)
      : (FTerms.definition * FTerms.definition Path.tbl) =
    let fuse = Focused.Branch.fuse_def in
    (fuse (FReduce.reduce_def main), Path.map_tbl fuse (FReduce.reduce_defs defs))

  let type_check (decs: FTypes.dec Path.tbl) (main: FTerms.definition)
      (defs: FTerms.definition Path.tbl)
      : (FTerms.definition Path.tbl, string) result =
    let ctx = FTerms.make_tc_context decs defs in
    Path.to_list (Path.add main.path main defs)
    |> List.fold_left (fun acc (path, def) ->
      match acc with
        Error _ -> acc  (* Short-circuit on first error *)
      | Ok acc_defs ->
        (match FTerms.check_def ctx def with
            Ok tdef -> Ok ((path, tdef) :: acc_defs)
        | Error e ->
            let msg = "Type error in " ^ Path.name path ^ ":\n" ^
            (Focused.Printing.check_error_to_string e) in
            Error msg)
    ) (Ok [])
    (* Reverse to maintain original order *)
    |> function
        Ok lst -> Ok (Path.of_list (List.rev lst))
      | Error msg -> Error msg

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

  let linearize (decs: FTypes.dec Path.tbl) (main: FTerms.definition) 
      (defs: FTerms.definition Path.tbl)
      : (ATypes.dec Path.tbl * ATerms.definition * ATerms.definition Path.tbl, string) result =
    try
      let axil_decs = Linearize.convert_decs decs in
      let axil_main = Linearize.linearize_def main in
      let axil_defs = Path.map_tbl Linearize.linearize_def defs in
      Ok (axil_decs, axil_main, axil_defs)
    with e ->
      Error (Printf.sprintf "Linearization error: %s" (Printexc.to_string e))

  let type_check (decs: ATypes.dec Path.tbl) (main: ATerms.definition)
      (defs: ATerms.definition Path.tbl)
      : (ATerms.definition Path.tbl, string) result =
    let ctx = ATerms.make_tc_context decs defs in
    Path.to_list (Path.add main.path main defs)
    |> List.fold_left (fun acc (path, def) ->
      match acc with
        Error _ -> acc
      | Ok acc_defs ->
        (match ATerms.check_def ctx def with
          Ok tdef -> Ok ((path, tdef) :: acc_defs)
        | Error e ->
            let msg = "Type error in " ^ Path.name path ^ ":\n" ^
            (Axil.Printing.check_error_to_string e) in
            Error msg)
    ) (Ok [])
    |> function
        Ok lst -> Ok (Path.of_list (List.rev lst))
      | Error msg -> Error msg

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
  module ACode = Aarch64.Code
  module AMachine = Aarch64.Semantics
  
  type architecture = AARCH64

  (** Compile Axil to assembly code list *)
  let compile (target: architecture) (main: ATm.definition) (defs: ATm.definition Path.tbl)
      : (ACode.code * int, string) result =
    match target with
      AARCH64 ->
        try Ok (Compile_aarch64.compile main defs)
        with e ->
          Error (Printf.sprintf "Compilation error: %s" (Printexc.to_string e))

  (** Compile Axil to assembly string *)
  let compile_to_string
      (target: architecture) 
      (name: string) (main: ATm.definition) (defs: ATm.definition Path.tbl)
      : (string, string) result =
    match target with
      AARCH64 ->
        try Ok (Compile_aarch64.compile_to_string name main defs)
        with e ->
          Error (Printf.sprintf "Compilation error: %s" (Printexc.to_string e))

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