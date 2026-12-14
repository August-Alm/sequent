(**
  module: Melcore.Promote
  description: Finds the definitions that can be used in types.

  A definition is promoted if
  - it has no type parameters, and its parameter and result types are
    promoted data types;
  - its body is built from variables, constructors of promoted data types,
    saturated calls of promoted definitions, and matches on variables;
  - every recursive call passes a strict part of one and the same parameter,
    and it is not mutually recursive.
  Calls of such a definition terminate, also on types with variables.
*)

open Common.Identifiers
open Types.MelcoreTypes
open Terms
module P = Common.Types.Promoted

exception Reject of string

let reject (reason: string) = raise (Reject reason)

let rec kind_of (tyctx: context) (ty: typ) : P.kind =
  match ty with
    Sgn (name, args) when Path.contains_key name tyctx.data_kinds ->
      P.Kind (name, List.map (kind_of tyctx) args)
  | _ -> reject "its types are not all promoted data types"

(* Head and arguments of an application *)
let rec spine (tm: term) : term * term list =
  match bare tm with
    App (f, arg) -> let (head, args) = spine f in (head, args @ [arg])
  | tm -> (tm, [])

(* in_progress: the definitions whose promotion led to this one. A
  definition is only looked at when it is asked for. *)
let rec promote (tyctx: context Lazy.t) (defs: term_def Lazy.t Path.tbl)
    (in_progress: Path.t list) (name: Path.t) : (P.fn, string) result =
  match P.known name with
    Some entry -> entry
  | None ->
      let entry = match Path.find_opt name defs with
          None -> Error "it is not a definition"
        | Some def ->
            (try Ok (convert tyctx defs (name :: in_progress) (Lazy.force def))
             with Reject reason -> Error reason)
      in
      P.add name entry;
      entry

and convert (tyctx: context Lazy.t) (defs: term_def Lazy.t Path.tbl)
    (in_progress: Path.t list) (def: term_def) : P.fn =
  let promote = promote tyctx defs in
  let tyctx = Lazy.force tyctx in
  if def.type_params <> [] then reject "it has type parameters";
  let params = List.map (fun (x, ty) -> (x, kind_of tyctx ty)) def.term_params in
  let result = kind_of tyctx def.return_type in
  let arity = List.length params in
  (* The parameters of which every recursive call so far passes a part *)
  let shrinking = ref (List.init arity Fun.id) in
  (* parts: variables bound by matching on a parameter or on a part of it *)
  let rec tree (parts: (Ident.t * int) list) (tm: term) : P.tree =
    let part_of x =
      Option.map snd (List.find_opt (fun (y, _) -> Ident.equal x y) parts) in
    match bare tm with
      Var x -> P.Var x
    | Ctor (data, ctor, ty_args, args) ->
        if not (Path.contains_key data tyctx.data_kinds) then
          reject ("the type of " ^ Path.basename ctor ^ " is not a promoted data type");
        P.Ctor (data, ctor, List.map (kind_of tyctx) ty_args,
          List.map (tree parts) args)
    | Match (scrut, branches) ->
        let x = match bare scrut with
            Var x -> x
          | _ -> reject "it matches on something other than a variable" in
        let whole =
          match List.find_index (fun (y, _) -> Ident.equal x y) params with
            Some i -> Some i | None -> part_of x in
        P.Match (x, List.map (fun (xtor, _, vars, body) ->
          let parts = match whole with
              Some i -> List.map (fun v -> (v, i)) vars @ parts
            | None -> parts in
          (xtor, vars, tree parts body)
        ) branches)
    | Sym _ | App _ ->
        (match spine tm with
          (Sym callee, args) when Path.equal callee def.name ->
            if List.length args <> arity then
              reject "a recursive call does not pass all arguments";
            shrinking := List.filter (fun i ->
              match bare (List.nth args i) with
                Var v -> part_of v = Some i | _ -> false
            ) !shrinking;
            if !shrinking = [] then
              reject "its recursive calls do not all pass a part of the same parameter";
            P.Call (callee, List.map (tree parts) args)
        | (Sym callee, args) ->
            if List.exists (Path.equal callee) in_progress then
              reject ("it is mutually recursive with " ^ Path.name callee);
            (match promote in_progress callee with
              Ok fn when List.length fn.params = List.length args ->
                P.Call (callee, List.map (tree parts) args)
            | Ok _ ->
                reject ("a call of " ^ Path.name callee ^ " does not pass all arguments")
            | Error _ ->
                reject ("it calls " ^ Path.name callee ^ ", which cannot be used in a type"))
        | _ -> reject "it applies something other than a definition")
    | _ ->
        reject "its body is not built from variables, constructors, calls of \
                definitions and matches on variables only"
  in
  { P.params; result; body = tree [] def.body }

(** The definitions of a program that types may call. Whether one can be
    used in types is found out when a type first calls it. *)
let register (decs: dec list) (defs: term_def Lazy.t Path.tbl) : unit =
  P.reset ();
  let tyctx = lazy (List.fold_left add_dec empty_context decs) in
  P.resolver := (fun name ->
    if Path.contains_key name defs then Some (promote tyctx defs [] name)
    else None)
