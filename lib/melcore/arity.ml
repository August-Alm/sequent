(**
  module: Melcore.Arity
  description: Definitions take all the arguments that they can, and calls
    give all that the definition takes.

  A definition that gives a function after tests only, as
    let step(i: int): int -> int = if(i < 0) then fun(n: int) => .. else ..
  makes a closure at each call, and a call of it inside that function is no
  tail call. It gets the argument of the function as a last parameter. That
  is how code in a monad of functions is written: a do block is a function
  of the state.
*)

open Common.External
open Common.Identifiers
open Types.MelcoreTypes
open Terms

(* A term that does no work, has no effect and cannot fail *)
let rec pure (tm: typed_term) : bool =
  match tm with
    TypedVar _ | TypedLit _ -> true
  | TypedBinop ((Add | Sub | Mul | Eq | Lt | And | Or
                | FAdd | FSub | FMul | FDiv | FEq | FLt), t, u) ->
      pure t && pure u
  | TypedUnop ((Not | ToFloat | ToInt | OfBits | Bits), t) -> pure t
  | _ -> false

(* A function after tests only: applying it later changes no order *)
let rec ready (tm: typed_term) : bool =
  match tm with
    TypedLam _ -> true
  | TypedIf (c, t, u, _) -> pure c && ready t && ready u
  | TypedMatch (scrut, clauses, _) ->
      pure scrut && clauses <> []
      && List.for_all (fun (_, _, _, body) -> ready body) clauses
  | TypedLet (_, t, u, _) -> pure t && ready u
  | _ -> false

let as_function (ty: typ) : (Path.t * typ * typ) option =
  match ty with
    Sgn (sym, [dom; cod]) when Common.Types.Prim.arrow_dtor sym <> None ->
      Some (sym, dom, cod)
  | _ -> None

(* The definition with the arguments of the function that its normalized
  body is ready to give as parameters. A reference keeps its type, which
  says the same with one arrow more. *)
let rec raised (def: typed_term_def) : typed_term_def =
  match as_function def.return_type with
    Some (_, dom, cod) when ready def.body ->
      let x = Ident.fresh () in
      raised { def with
        term_params = def.term_params @ [(x, dom)];
        return_type = cod;
        body = normalize (TypedApp (def.body, TypedVar (x, dom), cod)) }
  | _ -> def

(* The definition that a call applies: type arguments come first *)
let rec applied (tm: typed_term) : Path.t option =
  let rec named = function
      TypedIns (f, _, _, _) -> named f
    | TypedSym (p, _) -> Some p
    | _ -> None
  in
  match tm with TypedApp (f, _, _) -> applied f | _ -> named tm

let rec arguments (tm: typed_term) : int =
  match tm with TypedApp (f, _, _) -> 1 + arguments f | _ -> 0

(* tm as a function of its next k arguments *)
let rec expanded (k: int) (tm: typed_term) : typed_term =
  match as_function (get_type tm) with
    Some (sym, dom, cod) when k > 0 ->
      let x = Ident.fresh () in
      TypedLam (x, dom, expanded (k - 1) (TypedApp (tm, TypedVar (x, dom), cod)),
        Sgn (sym, [dom; cod]))
  | _ -> tm

(* A call that gives fewer arguments than its definition takes would go
  through one closure for each parameter: it becomes a function of the
  missing ones. Its arguments are evaluated before, once and in order. *)
let rec saturate (arity: Path.t -> int option) (tm: typed_term) : typed_term =
  match tm with
    TypedApp _ ->
      (match Option.bind (applied tm) arity with
        Some n when arguments tm < n ->
          let (call, lets) = named arity tm in
          List.fold_right (fun (x, t) body ->
            TypedLet (x, t, body, get_type body)
          ) lets (expanded (n - arguments tm) call)
      | _ -> spine arity tm)
  | _ -> map_subterms (saturate arity) tm

(* A call as it is, with what is inside its arguments looked at *)
and spine (arity: Path.t -> int option) (tm: typed_term) : typed_term =
  match tm with
    TypedApp (f, arg, ty) -> TypedApp (spine arity f, saturate arity arg, ty)
  | _ -> if applied tm <> None then tm else saturate arity tm

(* The call with a variable for each argument that is not a value, and
  what the variables stand for *)
and named (arity: Path.t -> int option) (tm: typed_term)
    : typed_term * (Ident.t * typed_term) list =
  match tm with
    TypedApp (f, arg, ty) ->
      let (f, lets) = named arity f in
      let arg = saturate arity arg in
      if is_value arg then (TypedApp (f, arg, ty), lets)
      else
        let x = Ident.fresh () in
        (TypedApp (f, TypedVar (x, get_type arg), ty), lets @ [(x, arg)])
  | _ -> (tm, [])

(** The normalized definitions with their arities raised and their calls
    saturated. A definition that is fixed keeps its parameters. *)
let definitions ~(fixed: Path.t -> bool) (defs: typed_definitions)
    : typed_definitions =
  let defs =
    Path.to_list defs
    |> List.map (fun (p, def) -> (p, if fixed p then def else raised def))
    |> Path.of_list in
  let arity p =
    Option.map (fun def -> List.length def.term_params) (Path.find_opt p defs)
  in
  Path.map_tbl (fun def ->
    { def with body = normalize (saturate arity def.body) }) defs
