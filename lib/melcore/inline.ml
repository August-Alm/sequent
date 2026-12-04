(**
  module: Melcore.Inline
  description: Calls of small definitions are replaced by their bodies.
*)

open Common.Identifiers
open Types.MelcoreTypes
open Terms

(* A definition of more terms than this is called, not copied *)
let limit = 30

let rec size (tm: typed_term) : int =
  List.fold_left (fun n t -> n + size t) 1 (subterms tm)

(* The definitions that a term names *)
let rec names (tm: typed_term) : Path.t list =
  let inside = List.concat_map names (subterms tm) in
  match tm with TypedSym (p, _) -> p :: inside | _ -> inside

(* The definition that a term applies, with the type and term arguments *)
let rec spine (tm: typed_term) (tys: typ list) (args: typed_term list)
    : (Path.t * typ list * typed_term list) option =
  match tm with
    TypedApp (f, arg, _) when tys = [] -> spine f tys (arg :: args)
  | TypedIns (f, ty, _, _) -> spine f (ty :: tys) args
  | TypedSym (p, _) -> Some (p, tys, args)
  | _ -> None

(** The definitions, with each call of a small definition replaced by its
    body. The call has to give all arguments, and the definition must not
    call itself. An argument is evaluated once, as before: unless it is a
    value, the body gets it through a let. *)
let definitions (defs: typed_definitions) : typed_definitions =
  (* A definition that still takes arguments is a function: a value *)
  let value (tm: typed_term) : bool =
    is_value tm ||
    (match spine tm [] [] with
      Some (p, tys, []) ->
        (match Path.find_opt p defs with
          Some def ->
            def.term_params <> []
            || List.length tys < List.length def.type_params
        | None -> false)
    | _ -> false)
  in
  let finished = ref Path.emptytbl in
  (* visiting: the definitions whose bodies are being worked on. A call of
    one of them stays, which is where a cycle of definitions ends. *)
  let rec inlined (visiting: Path.t list) (p: Path.t) (def: typed_term_def)
      : typed_term_def =
    match Path.find_opt p !finished with
      Some def -> def
    | None ->
        let def = { def with body = term (p :: visiting) def.body } in
        finished := Path.add p def !finished;
        def
  and term (visiting: Path.t list) (tm: typed_term) : typed_term =
    let callee = match spine tm [] [] with
        Some (p, tys, args) when not (List.exists (Path.equal p) visiting) ->
          (match Path.find_opt p defs with
            Some def when List.length tys = List.length def.type_params
                          && List.length args = List.length def.term_params ->
              let def = inlined visiting p def in
              if size def.body <= limit
                 && not (List.exists (Path.equal p) (names def.body))
              then Some (copy_typed_def def, tys, args)
              else None
          | _ -> None)
      | _ -> None
    in
    match callee with
      Some (def, tys, args) ->
        let sbs = List.fold_left2 (fun sbs (a, _) ty -> Ident.add a ty sbs)
          Ident.emptytbl def.type_params tys in
        List.fold_right2 (fun (x, _) arg body ->
          let arg = term visiting arg in
          if value arg then subst_term_in_typed_term x arg body
          else TypedLet (x, arg, body, get_type body)
        ) def.term_params args (subst_type_in_typed_term sbs def.body)
    | None -> map_subterms (term visiting) tm
  in
  Path.to_list defs
  |> List.map (fun (p, def) -> (p, inlined [] p def))
  |> Path.of_list
