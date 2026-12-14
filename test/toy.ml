(**
  A toy base language for testing the module language: definitions with
  declared types, abstract and manifest types, and enumerations.
*)

open Common.Identifiers
open Modules.Syntax

module Lang = struct
  type ty =
      Int
    | Fun of ty list * ty
    (* A type component of a structure *)
    | Named of Path.t
    (* The type of a definition: a type that mentions a value *)
    | Typeof of Path.t

  type exp =
      Num of int
    | Local of string
    | Global of Path.t
    (* A constructor is named under its type: color.red *)
    | Con of Path.t
    | Call of exp * exp list

  type term = { params: (string * ty) list; result: ty; body: exp }
  type typed_term = { def: term; body_type: ty }
  type val_type = ty
  type def_type = ty
  (* An enumeration is a type declared with its constructors *)
  type kind = Opaque | Enum of string list

  let rec subst_type (sub: Path.subst) (t: ty) : ty =
    match t with
      Int -> Int
    | Fun (args, res) ->
        Fun (List.map (subst_type sub) args, subst_type sub res)
    | Named p -> Named (Path.path p sub)
    | Typeof p -> Typeof (Path.path p sub)

  let subst_valtype = subst_type
  let subst_deftype = subst_type
  let subst_kind (_: Path.subst) (kind: kind) : kind = kind

  let rec subst_exp (sub: Path.subst) (e: exp) : exp =
    match e with
      Num _ | Local _ -> e
    | Global p -> Global (Path.path p sub)
    | Con p -> Con (Path.path p sub)
    | Call (f, args) -> Call (subst_exp sub f, List.map (subst_exp sub) args)

  let subst_term (sub: Path.subst) (tm: term) : term =
    { params = List.map (fun (x, t) -> (x, subst_type sub t)) tm.params
    ; result = subst_type sub tm.result
    ; body = subst_exp sub tm.body
    }
end

module Mod = Mod_syntax(Lang)
module Env = Modules.Env.Env(Mod)

module Typing = struct
  module Core = Lang
  module Env = Env
  open Lang

  (* A manifest type is its definition, typeof(x) is the type of x *)
  let rec expand (env: Env.t) (t: ty) : ty =
    match t with
      Named p ->
        (match (Env.find_type p env).manifest with
          Some t' -> expand env t' | None -> t)
    | Typeof p -> expand env (Env.find_value p env)
    | Int | Fun _ -> t

  let rec equal (env: Env.t) (t1: ty) (t2: ty) : bool =
    match expand env t1, expand env t2 with
      Int, Int -> true
    | Fun (args1, res1), Fun (args2, res2) ->
        List.length args1 = List.length args2
        && List.for_all2 (equal env) args1 args2
        && equal env res1 res2
    | Named p1, Named p2 -> Path.equal p1 p2
    | _ -> false

  let rec check_type (env: Env.t) (t: ty) : unit =
    match t with
      Int -> ()
    | Fun (args, res) -> List.iter (check_type env) args; check_type env res
    | Named p -> ignore (Env.find_type p env)
    | Typeof p -> ignore (Env.find_value p env)

  let valtype_of_term (tm: term) : val_type =
    match tm.params with
      [] -> tm.result
    | params -> Fun (List.map snd params, tm.result)

  let rec infer (env: Env.t) (locals: (string * ty) list) (e: exp) : ty =
    match e with
      Num _ -> Int
    | Local x ->
        (match List.assoc_opt x locals with
          Some t -> t | None -> error ("unbound variable " ^ x))
    | Global p -> Env.find_value p env
    | Con p ->
        (match Path.split p with
          Some (type_path, name) ->
            (match (Env.find_type type_path env).kind with
              Enum names when List.mem name names -> Named type_path
            | _ ->
                error (Path.name type_path ^ " has no constructor " ^ name))
        | None -> error ("constructor without a type: " ^ Path.name p))
    | Call (f, args) ->
        (match expand env (infer env locals f) with
          Fun (params, res) when List.length params = List.length args ->
            List.iter2 (fun param arg ->
              if not (equal env param (infer env locals arg)) then
                error "an argument does not have the type of its parameter"
            ) params args;
            res
        | _ -> error "call of something that does not take these arguments")

  type context = Env.t
  let context (env: Env.t) : context = env

  let check_group (env: Env.t) (terms: (Ident.t * term) list)
      : (Ident.t * (typed_term, Common.Diagnostic.t) result) list =
    List.map (fun (id, tm) ->
      check_type env (valtype_of_term tm);
      let body_type = infer env tm.params tm.body in
      if not (equal env body_type tm.result) then
        error ("the body of " ^ Ident.name id ^
               " does not have the declared type");
      (id, Ok { def = tm; body_type })
    ) terms

  let check_valtype = check_type
  let check_kind (_: Env.t) (_: kind) : unit = ()

  let kind_deftype (env: Env.t) (t: ty) : kind =
    check_type env t;
    match expand env t with
      Named p -> (Env.find_type p env).kind | Int | Fun _ | Typeof _ -> Opaque

  let valtype_match = equal
  let kind_match (_: Env.t) (kind: kind) (spec: kind) : bool =
    spec = Opaque || kind = spec
  let deftype_equiv (env: Env.t) (_: kind) (t1: ty) (t2: ty) : bool =
    equal env t1 t2
  let deftype_of_path (p: Path.t) (_: kind) : ty = Named p
end

module Mod_typing = Modules.Typing.Mod_typing(Mod)(Env)(Typing)
module Link = Modules.Link.Mod_link(Mod)
