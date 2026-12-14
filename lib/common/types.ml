(**
  module: Common.Types
  description: A modularized type system.

  It incorporates the following features:
  - Polarity (positive/negative) to distinguish data and codata types
  - Chirality (producer/consumer) to distinguish terms
  - Higher-kinded types, with type variables of higher kind applied to types
  - Kinds that bound how the values of the types of a variable are used
  - Generalized algebraic data types
  - Generalized algebraic codata types
  - Algebraic data types automatically promoted to the kind level
  - Definitions over promoted data types that can be called in types
*)

open External
open Uses
open Identifiers

module Prim = struct
  let unit_sym = Path.of_primitive 1 "unit"
  let the_unit_sym = Path.access unit_sym "()"
  let fun_sym = Path.of_primitive 2 "fun"
  let apply_sym = Path.access fun_sym "apply"
  let lower_sym = Path.of_primitive 3 "lower"
  let return_sym = Path.access lower_sym "return"
  let raise_sym = Path.of_primitive 4 "raise"
  let thunk_sym = Path.access raise_sym "thunk"
  let lack_sym = Path.of_primitive 5 "lack"
  let lack_ctor_sym = Path.access lack_sym "mk"
  let boxed_sym = Path.of_primitive 6 "boxed"
  let boxed_ctor_sym = Path.access boxed_sym "mk"
  let lolli_sym = Path.of_primitive 7 "lolli"
  let call_sym = Path.access lolli_sym "call"
  let boxed_float_sym = Path.of_primitive 8 "boxed_float"
  let boxed_float_ctor_sym = Path.access boxed_float_sym "mk"

  (* The destructor of a function type: apply for ->, call for -o *)
  let arrow_dtor (sym: Path.t) : Path.t option =
    if Path.equal sym fun_sym then Some apply_sym
    else if Path.equal sym lolli_sym then Some call_sym
    else None
end

(* Definitions usable in types. The types of all stages share one table,
  since unification has no context to carry them. *)
module Promoted = struct
  (* A closed kind: a promoted data type applied to kinds *)
  type kind = Kind of Path.t * kind list

  type tree =
      Var of Ident.t
    (* data type, constructor, type arguments, arguments *)
    | Ctor of Path.t * Path.t * kind list * tree list
    | Call of Path.t * tree list
    (* matched variable; constructor, bound variables and body per branch *)
    | Match of Ident.t * (Path.t * Ident.t list * tree) list

  type fn = { params: (Ident.t * kind) list; result: kind; body: tree }

  (* Error is the reason why a definition cannot be used in types *)
  let table : (fn, string) result Path.tbl ref = ref Path.emptytbl

  (* What tells of a definition that the table does not have yet, when a
    type first calls it *)
  let resolver : (Path.t -> (fn, string) result option) ref =
    ref (fun _ -> None)

  let reset () = table := Path.emptytbl; resolver := (fun _ -> None)
  let add (name: Path.t) (entry: (fn, string) result) =
    table := Path.add name entry !table
  let known (name: Path.t) = Path.find_opt name !table
  let find (name: Path.t) =
    match known name with
      Some entry -> Some entry
    | None ->
        let found = !resolver name in
        Option.iter (add name) found;
        found
end

module type BASE = sig
  type polarity
  val eq_polarity: polarity -> polarity -> bool
  val code_polarity: polarity
  val data_polarity: polarity
  val polarities: polarity list
  (* The usage that a base kind bounds its types by, where kinds say that *)
  val usage: polarity -> use
  val with_usage: use -> polarity -> polarity

  type 'a chiral
  val chiral_map: ('a -> 'b) -> 'a chiral -> 'b chiral
  val strip_chirality: 'a chiral -> 'a
  val mk_producer: 'a -> 'a chiral
  val mk_consumer: 'a -> 'a chiral
  val is_producer: 'a chiral -> bool
  val is_consumer: 'a chiral -> bool
end

(* For a language whose kinds say nothing of usage *)
module Plain_kinds = struct
  let usage _ = Unr
  let with_usage _ polarity = polarity
end

type data_sort = Data | Codata

module TypeSystem(Base: BASE) = struct

  let ( let* ) = Result.bind

  (* Types *)
  type typ =
      Base of Base.polarity (* Base kinds *)
    | Arrow of typ * typ (* Only for kinds *)
    | Ext of ext_type
    | TVar of Ident.t
    | TMeta of Ident.t
    (* A variable or unknown of higher kind at arguments: built with app *)
    | TApp of typ * typ list
    | Sgn of Path.t * typ list (* Signatures; applied data or codata type *)
    | PromotedCtor of Path.t * Path.t * typ list
    | PromotedFun of Path.t * typ list (* Call of a promoted definition *)
    | Forall of Ident.t * typ * typ (* ∀(x: k). body, has kind - when x: k implies body: - *)
    | Dest of typ (* Destination type *)

  let as_typ = fun pol -> Base pol

  (* The bound of a type variable of this kind: the usage where the kind ends *)
  let rec kind_usage (k: typ) : use =
    match k with
      Base p -> Base.usage p
    | Arrow (_, result) -> kind_usage result
    | _ -> Unr

  (* The kind with that usage *)
  let rec bounded (u: use) (k: typ) : typ =
    match k with
      Base p -> Base (Base.with_usage u p)
    | Arrow (param, result) -> Arrow (param, bounded u result)
    | _ -> k

  (* The kind without usages: kind checking does not compare them *)
  let rec plain_kind (k: typ) : typ =
    match k with
      Base p -> Base (Base.with_usage Unr p)
    | Arrow (param, result) -> Arrow (plain_kind param, plain_kind result)
    | Sgn (name, args) -> Sgn (name, List.map plain_kind args)
    | _ -> k

  type chiral_typ = typ Base.chiral

  (* The types directly inside a type *)
  let parts (t: typ) : typ list =
    match t with
      Base _ | Ext _ | TVar _ | TMeta _ -> []
    | TApp (head, args) -> head :: args
    | Arrow (t1, t2) | Forall (_, t1, t2) -> [t1; t2]
    | Sgn (_, args) | PromotedCtor (_, _, args) | PromotedFun (_, args) -> args
    | Dest t' -> [t']

  let strip_chirality = Base.strip_chirality

  let chiral_map = Base.chiral_map

  (* How a binding may be used follows from its type: see typ_usage *)
  let prd t = Base.mk_producer t

  let cns t = Base.mk_consumer t

  let polarity_of_data_sort = function
      Data -> Base.data_polarity | Codata -> Base.code_polarity
    
  let data_sort_as_typ ds = as_typ (polarity_of_data_sort ds)

  (* Constructor or destructor
    In the Melcore language, a destructor syntactically declared as
      dtor: {qi's} main -> argN -> ... -> arg0
    has
      - quantified = qi's
      - existential = [] (we don't allow it)
      - argument_types = [arg0; ...; argN] (in reverse order for easier unification)
      - main = the "this"-type *)
  type xtor =
    { name: Path.t
    ; quantified: (Ident.t * typ) list
    ; existentials: (Ident.t * typ) list
    ; argument_types: chiral_typ list
    (* `main` is the result type of data types and the "this"
      type of codata types *)
    ; main: typ
    (* Original position in the declaration's xtor list.
      Used for consistent tag dispatch across instantiations. *)
    ; original_index: int
    }

  (* Declaration 
     
    An instantiated declaration has:
    - param_kinds = [] (no more parameters to bind)
    - type_args = the types that were substituted for parameters
    
    For example, lower[Int] has name=lower, param_kinds=[], type_args=[Int].
  *)
  type dec =
    { name: Path.t
    ; data_sort: data_sort
    ; usage: use  (* Declared usage of the values of this type *)
    ; param_kinds: typ list
    ; type_args: typ list  (* Instantiation arguments, empty for uninstantiated *)
    ; xtors: xtor list
    }

  (* Usage of the values of a type. Destinations are linear, a declared type
    has its declared usage, and a type variable the usage it is bound by.
    Data holds its type arguments, so it is linear if one of them is; a
    variable at arguments may stand for data. *)
  let rec typ_usage (decs: dec Path.tbl) (var_use: Ident.t -> use) (t: typ)
      : use =
    match t with
      Dest _ -> Lin
    | TVar v -> var_use v
    | TApp (head, args) ->
        if List.exists (fun a -> typ_usage decs var_use a = Lin) args
        then Lin else typ_usage decs var_use head
    | Sgn (name, args) ->
        (match Path.find_opt name decs with
          None -> Unr
        | Some dec ->
            if dec.data_sort = Data
              && List.exists (fun a -> typ_usage decs var_use a = Lin) args
            then Lin else dec.usage)
    | _ -> Unr

  (* Promoted constructor info *)
  type promoted_ctor_info =
    { quantified : (Ident.t * typ) list
    ; arg_kinds : typ list
    ; result_kind : typ
    }
  
  (* Kind errors *)
  type kind_error =
      Unbound_type_variable of Ident.t
    | Unbound_meta_variable of Ident.t
    | Unknown_data_type of Path.t
    | Unknown_promoted_ctor of Path.t * Path.t
    | Not_a_type_function of Path.t * string
    | Not_a_promoted_type of Path.t
    | Invalid_kind of typ
    | Kind_mismatch of { expected: typ; actual: typ; in_type: typ }
    | Arity_mismatch of { kind: typ option; num_args: int }
    | Arrow_domain_not_typ of typ
    | Arrow_codomain_not_typ of typ
    | Too_many_arguments of { kind: typ; extra_args: typ list }

  let ident_find (v: Ident.t) (tbl: 'a Ident.tbl) (err: kind_error) : ('a, kind_error) result =
    match Ident.find_opt v tbl with Some x -> Ok x | None -> Error err

  let path_find (p: Path.t) (tbl: 'a Path.tbl) (err: kind_error) : ('a, kind_error) result =
    match Path.find_opt p tbl with Some x -> Ok x | None -> Error err

  (* Substitution *)
  type subst = typ Ident.tbl

  (* Context *)
  type context =
    { decs: dec Path.tbl
    ; data_kinds: typ Path.tbl
    ; promoted_ctors: promoted_ctor_info Path.tbl
    ; subst: subst
    ; typ_vars: typ Ident.tbl
    (* Types known by kind and usage only: declarations without xtors *)
    ; abstract: Path.t list
    }

  (* Usage of the values of a type: the kind of a variable in scope bounds it *)
  let usage_in (ctx: context) (t: typ) : use =
    typ_usage ctx.decs (fun v ->
      match Ident.find_opt v ctx.typ_vars with
        Some k -> kind_usage k | None -> Unr) t

  (* Paths for identifiers, in the names of types, xtors and definitions:
    with M for X, X.t becomes M.t. Type variables are not affected. *)
  let rec subst_paths (sub: Path.subst) (t: typ) : typ =
    let go = subst_paths sub in
    match t with
      Sgn (name, args) -> Sgn (Path.path name sub, List.map go args)
    | TApp (head, args) -> TApp (go head, List.map go args)
    | PromotedCtor (d, c, args) ->
        PromotedCtor (Path.path d sub, Path.path c sub, List.map go args)
    | PromotedFun (f, args) -> PromotedFun (Path.path f sub, List.map go args)
    | Arrow (t1, t2) -> Arrow (go t1, go t2)
    | Forall (x, k, body) -> Forall (x, go k, go body)
    | Dest t' -> Dest (go t')
    | Base _ | Ext _ | TVar _ | TMeta _ -> t

  (* The type with var applied to its type variables, bound or not *)
  let rec rename_vars (var: Ident.t -> Ident.t) (t: typ) : typ =
    let go = rename_vars var in
    match t with
      TVar x -> TVar (var x)
    | TApp (head, args) -> TApp (go head, List.map go args)
    | Forall (x, k, body) -> Forall (var x, go k, go body)
    | Sgn (name, args) -> Sgn (name, List.map go args)
    | PromotedCtor (d, c, args) -> PromotedCtor (d, c, List.map go args)
    | PromotedFun (f, args) -> PromotedFun (f, List.map go args)
    | Arrow (t1, t2) -> Arrow (go t1, go t2)
    | Dest t' -> Dest (go t')
    | Base _ | Ext _ | TMeta _ -> t

  let subst_paths_xtor (sub: Path.subst) (x: xtor) : xtor =
    let binder (v, k) = (v, subst_paths sub k) in
    { name = Path.path x.name sub
    ; quantified = List.map binder x.quantified
    ; existentials = List.map binder x.existentials
    ; argument_types = List.map (chiral_map (subst_paths sub)) x.argument_types
    ; main = subst_paths sub x.main
    ; original_index = x.original_index
    }

  let subst_paths_dec (sub: Path.subst) (d: dec) : dec =
    { name = Path.path d.name sub
    ; data_sort = d.data_sort
    ; usage = d.usage
    ; param_kinds = List.map (subst_paths sub) d.param_kinds
    ; type_args = List.map (subst_paths sub) d.type_args
    ; xtors = List.map (subst_paths_xtor sub) d.xtors
    }

  (* With ~calls:false, an occurrence in an argument of a call does not count *)
  let rec occurs ?(calls=true) v t =
    let occurs = occurs ~calls in
    match t with
      TVar v' -> Ident.equal v v'
    | TMeta v' -> Ident.equal v v'
    | TApp (head, args) -> occurs v head || List.exists (occurs v) args
    | Arrow (t1, t2) -> occurs v t1 || occurs v t2
    | Forall (x, k, body) -> occurs v k || (not (Ident.equal v x) && occurs v body)
    | Sgn (_, args) -> List.exists (occurs v) args
    | PromotedCtor (_, _, args) -> List.exists (occurs v) args
    | PromotedFun (_, args) -> calls && List.exists (occurs v) args
    | Dest t' -> occurs v t'
    | _ -> false

  (* The manifest types with parameters, by name: parameters and body. The
    name of one without all its arguments is a type of higher kind. As for
    Promoted, the table is global: substitution has no context. *)
  let type_functions : ((Ident.t * typ) list * typ) Path.tbl ref =
    ref Path.emptytbl

  let rec apply_fresh_subst sbs t =
    match t with
      TVar v ->
        (match Ident.find_opt v sbs with Some t' -> t' | None -> t)
    | TMeta v ->
        (match Ident.find_opt v sbs with Some t' -> t' | None -> t)
    | TApp (head, args) ->
        app (apply_fresh_subst sbs head) (List.map (apply_fresh_subst sbs) args)
    | Arrow (t1, t2) ->
        Arrow (apply_fresh_subst sbs t1, apply_fresh_subst sbs t2)
    | Sgn (name, args) ->
        Sgn (name, List.map (apply_fresh_subst sbs) args)
    | PromotedCtor (d, c, args) ->
        PromotedCtor (d, c, List.map (apply_fresh_subst sbs) args)
    | PromotedFun (f, args) ->
        PromotedFun (f, List.map (apply_fresh_subst sbs) args)
    | Forall (x, k, body) ->
        (* Avoid capture: x is renamed if sbs replaces it or brings it in *)
        let clashes = Ident.contains_key x sbs
          || List.exists (fun (_, t') -> occurs x t') (Ident.to_list sbs) in
        if clashes then
          let x' = Ident.mk (Ident.name x) in
          let body' = apply_fresh_subst (Ident.add x (TVar x') Ident.emptytbl) body in
          Forall (x', apply_fresh_subst sbs k, apply_fresh_subst sbs body')
        else
          Forall (x, apply_fresh_subst sbs k, apply_fresh_subst sbs body)
    | Dest t' -> Dest (apply_fresh_subst sbs t')
    | _ -> t

  (* A type at more arguments. A declared type takes them itself, and a
    manifest type that then has all its arguments is its body at them. *)
  and app (head: typ) (args: typ list) : typ =
    match head, args with
      _, [] -> head
    | Sgn (name, first), _ ->
        let all = first @ args in
        (match Path.find_opt name !type_functions with
          Some (params, body) when List.length params = List.length all ->
            let sbs = List.fold_left2 (fun sbs (x, _) arg ->
              Ident.add x arg sbs) Ident.emptytbl params all in
            apply_fresh_subst sbs body
        | _ -> Sgn (name, all))
    | TApp (h, first), _ -> TApp (h, first @ args)
    | _ -> TApp (head, args)

  let rec apply_subst sbs t =
    match t with
      TMeta v ->
        (match Ident.find_opt v sbs with
          Some t' -> apply_subst sbs t'
        | None -> t)
    | TVar v ->
        (* Also resolve TVars if mapped (for pattern-bound type vars) *)
        (match Ident.find_opt v sbs with
          Some t' -> apply_subst sbs t'
        | None -> t)
    | TApp (head, args) ->
        app (apply_subst sbs head) (List.map (apply_subst sbs) args)
    | Arrow (t1, t2) -> Arrow (apply_subst sbs t1, apply_subst sbs t2)
    | Sgn (name, args) -> Sgn (name, List.map (apply_subst sbs) args)
    | PromotedCtor (data_name, ctor_name, args) ->
        PromotedCtor (data_name, ctor_name, List.map (apply_subst sbs) args)
    | PromotedFun (f, args) -> PromotedFun (f, List.map (apply_subst sbs) args)
    | Dest t' -> Dest (apply_subst sbs t')
    | _ -> t

  (* The type with f applied to the types directly inside it *)
  let map_parts (f: typ -> typ) (t: typ) : typ =
    match t with
      Base _ | Ext _ | TVar _ | TMeta _ -> t
    | TApp (head, args) -> app (f head) (List.map f args)
    | Arrow (t1, t2) -> Arrow (f t1, f t2)
    | Forall (x, k, body) -> Forall (x, f k, f body)
    | Sgn (name, args) -> Sgn (name, List.map f args)
    | PromotedCtor (d, c, args) -> PromotedCtor (d, c, List.map f args)
    | PromotedFun (g, args) -> PromotedFun (g, List.map f args)
    | Dest t' -> Dest (f t')

  let rec of_kind (Promoted.Kind (name, args)) : typ =
    Sgn (name, List.map of_kind args)

  (* Unfold a call. Error has the matched argument that is not a constructor,
    if the definition is known. *)
  let rec unfold (f: Path.t) (args: typ list) : (typ, typ option) result =
    match Promoted.find f with
      Some (Ok fn) when List.length fn.params = List.length args ->
        let env = List.fold_left2 (fun env (x, _) arg -> Ident.add x arg env)
          Ident.emptytbl fn.params args in
        eval env fn.body
    | _ -> Error None

  and eval (env: typ Ident.tbl) (tree: Promoted.tree)
      : (typ, typ option) result =
    let eval_all trees =
      List.fold_right (fun tree acc ->
        let* rest = acc in
        let* t = eval env tree in
        Ok (t :: rest)
      ) trees (Ok [])
    in
    match tree with
      Promoted.Var x -> Ok (Ident.find x env)
    | Promoted.Ctor (data, ctor, kinds, args) ->
        let* args = eval_all args in
        Ok (PromotedCtor (data, ctor, List.map of_kind kinds @ args))
    | Promoted.Call (f, args) ->
        let* args = eval_all args in
        Ok (PromotedFun (f, args))
    | Promoted.Match (x, branches) ->
        let scrutinee = whnf (Ident.find x env) in
        (match scrutinee with
          PromotedCtor (_, ctor, args) ->
            let branch = List.find_opt (fun (c, vars, _) ->
              Path.equal c ctor && List.length vars <= List.length args
            ) branches in
            (match branch with
              Some (_, vars, body) ->
                (* The arguments start with the type arguments *)
                let skip = List.length args - List.length vars in
                let fields = List.filteri (fun i _ -> i >= skip) args in
                let env = List.fold_left2 (fun env x t -> Ident.add x t env)
                  env vars fields in
                eval env body
            | None -> Error (Some scrutinee))
        | _ -> Error (Some scrutinee))

  (* Head normal form: calls are unfolded until one waits for an argument *)
  and whnf (t: typ) : typ =
    match t with
      PromotedFun (f, args) ->
        (match unfold f args with Ok t' -> whnf t' | Error _ -> t)
    | _ -> t

  let rec normal_form (t: typ) : typ =
    match whnf t with
      Arrow (t1, t2) -> Arrow (normal_form t1, normal_form t2)
    | TApp (head, args) -> TApp (head, List.map normal_form args)
    | Sgn (name, args) -> Sgn (name, List.map normal_form args)
    | PromotedCtor (d, c, args) -> PromotedCtor (d, c, List.map normal_form args)
    | PromotedFun (f, args) -> PromotedFun (f, List.map normal_form args)
    | Forall (x, k, body) -> Forall (x, normal_form k, normal_form body)
    | Dest t' -> Dest (normal_form t')
    | t' -> t'

  (* The variable that the first stuck call in a type waits for *)
  let rec waits_for (t: typ) : Ident.t option =
    match whnf t with
      PromotedFun (f, args) ->
        (match unfold f args with
          Error (Some (TVar v | TMeta v)) -> Some v
        | Error (Some arg) -> waits_for arg
        | _ -> List.find_map waits_for args)
    | Sgn (_, args) | PromotedCtor (_, _, args) | TApp (_, args) ->
        List.find_map waits_for args
    | _ -> None

  (* Equal as they stand, with nothing left to solve *)
  let rec identical (t1: typ) (t2: typ) : bool =
    let all ts1 ts2 =
      List.length ts1 = List.length ts2 && List.for_all2 identical ts1 ts2 in
    match whnf t1, whnf t2 with
      TVar v1, TVar v2 | TMeta v1, TMeta v2 -> Ident.equal v1 v2
    | TApp (h1, ts1), TApp (h2, ts2) -> identical h1 h2 && all ts1 ts2
    | Sgn (n1, ts1), Sgn (n2, ts2) -> Path.equal n1 n2 && all ts1 ts2
    | PromotedCtor (_, c1, ts1), PromotedCtor (_, c2, ts2) ->
        Path.equal c1 c2 && all ts1 ts2
    | PromotedFun (f1, ts1), PromotedFun (f2, ts2) ->
        Path.equal f1 f2 && all ts1 ts2
    | _ -> false

  (* Set while checking code that runs only if an undecided equation holds.
    What follows from the equation is not derived; instead, type-level
    values that differ are let through. *)
  let assuming = ref false

  let assume (check: unit -> 'a) : 'a =
    let outer = !assuming in
    assuming := true;
    Fun.protect ~finally:(fun () -> assuming := outer) check

  (* The solution that after has for an unknown and before did not have,
    if one of them mentions one of the variables *)
  let escapes (vars: Ident.t list) (before: subst) (after: subst) : typ option =
    List.find_map (fun (m, _) ->
      if Ident.contains_key m before || List.exists (Ident.equal m) vars
      then None
      else
        let solution = apply_subst after (TMeta m) in
        if List.exists (fun v -> occurs v solution) vars then Some solution
        else None
    ) (Ident.to_list after)

  (* An equation with a stuck call can be neither solved nor refuted:
    undecided says if it may pass, and nothing is learned from it. With
    scoped, the variable of two ∀ types is known only inside of them: no
    unknown is solved with it. A variable at arguments can only be a declared
    type at its first arguments: types are not functions. *)
  let rec unify_with ?(scoped=false) (undecided: typ -> typ -> bool) t1 t2 sbs =
    let unify = unify_with ~scoped undecided in
    let rec fold_zip acc = function
      | [], [] -> acc
      | x :: xs, y :: ys ->
          Option.bind acc (fun subst' ->
            fold_zip (unify x y subst') (xs, ys))
      | _ -> None
    in
    (* head at args is the type that prefix makes of the first of all, at the rest *)
    let unify_app head args (prefix: typ list -> typ) all =
      let extra = List.length all - List.length args in
      let first = List.filteri (fun i _ -> i < extra) all in
      let last = List.filteri (fun i _ -> i >= extra) all in
      fold_zip (unify head (prefix first) sbs) (args, last)
    in
    let t1 = whnf (apply_subst sbs t1) in
    let t2 = whnf (apply_subst sbs t2) in
    let pass () = if undecided t1 t2 then Some sbs else None in
    let result = match t1, t2 with
      TVar v1, TVar v2 when Ident.equal v1 v2 -> Some sbs
    | TMeta v1, TMeta v2 when Ident.equal v1 v2 -> Some sbs
    | TMeta v, t | t, TMeta v ->
        if not (occurs v t) then Some (Ident.add v t sbs)
        else if occurs ~calls:false v t then None
        else pass ()
    | PromotedFun _, PromotedFun _ when identical t1 t2 -> Some sbs
    | PromotedFun _, _ | _, PromotedFun _ -> pass ()
    | TApp (h1, args1), TApp (h2, args2) ->
        if List.length args1 <= List.length args2
        then unify_app h1 args1 (app h2) args2
        else unify_app h2 args2 (app h1) args1
    | TApp (head, args), Sgn (name, all) | Sgn (name, all), TApp (head, args)
        when List.length args <= List.length all ->
        unify_app head args (fun first -> Sgn (name, first)) all
    | TVar _, _ | _, TVar _ -> None
    | Arrow (a1, b1), Arrow (a2, b2) ->
        Option.bind (unify a1 a2 sbs) (unify b1 b2)
    | Forall (x1, k1, body1), Forall (x2, k2, body2) ->
        (* Both variables stand for one new one, also where the solution of
          an unknown mentions them *)
        let x = Ident.mk (Ident.name x1) in
        let inside = Ident.add x1 (TVar x) (Ident.add x2 (TVar x) sbs) in
        Option.bind
          (Option.bind (unify k1 k2 inside) (unify body1 body2))
          (fun sbs' ->
            let sbs' = Ident.remove x1 (Ident.remove x2 sbs') in
            if scoped && escapes [x; x1; x2] sbs sbs' <> None then None
            else Some sbs')
    | Ext e, Ext e' when e = e' -> Some sbs
    | Base pol1, Base pol2 when Base.eq_polarity pol1 pol2 -> Some sbs
    | Sgn (name1, args1), Sgn (name2, args2) when
          Path.equal name1 name2 &&
          List.length args1 = List.length args2 ->
        fold_zip (Some sbs) (args1, args2)
    | PromotedCtor (d1, c1, args1), PromotedCtor (d2, c2, args2) when
          Path.equal d1 d2 && Path.equal c1 c2 &&
          List.length args1 = List.length args2 ->
        fold_zip (Some sbs) (args1, args2)
    | Dest t1', Dest t2' -> unify t1' t2' sbs
    | _ -> None
    in
    match result, t1, t2 with
      None, (PromotedCtor _ | PromotedFun _), _
    | None, _, (PromotedCtor _ | PromotedFun _) when !assuming -> Some sbs
    | _ -> result

  let unify t1 t2 sbs = unify_with (fun _ _ -> false) t1 t2 sbs

  (** Two ∀ types that are equal only if an unknown from outside is solved
      with their variable: the variable and that solution *)
  let escaping t1 t2 sbs : (Ident.t * typ) option =
    match whnf (apply_subst sbs t1), whnf (apply_subst sbs t2) with
      Forall (x1, _, body1), Forall (x2, _, body2) ->
        let inside = Ident.add x2 (TVar x1) sbs in
        Option.bind
          (unify_with (fun _ _ -> false) body1 body2 inside)
          (fun sbs' ->
            Option.map (fun ty -> (x1, ty)) (escapes [x1; x2] sbs sbs'))
    | _ -> None

  let equiv sbs t1 t2 =
    match unify t1 t2 sbs with Some _ -> true | None -> false

  let freshen_meta quantified =
    let fresh_vars, subst =
      List.fold_left (fun (vars, s) (v, k) ->
        let fresh = Ident.mk (Ident.name v) in
        ((fresh, k) :: vars, Ident.add v (TMeta fresh) s)
      ) ([], Ident.emptytbl) quantified
    in (List.rev fresh_vars, subst)

  let freshen_rigid quantified =
    let fresh_vars, subst =
      List.fold_left (fun (vars, s) (v, k) ->
        let fresh = Ident.mk (Ident.name v) in
        ((fresh, k) :: vars, Ident.add v (TVar fresh) s)
      ) ([], Ident.emptytbl) quantified
    in (List.rev fresh_vars, subst)

  let freshen_kinds (kinds: typ list) : (Ident.t * typ) list =
    List.map (fun k -> (Ident.fresh (), k)) kinds

  (* A constructor is promotable (can be lifted to the type/kind level) if:
    1. It has no existential variables
    2. All its argument types are producer types (Prd)
    3. Its result type is the canonical form:
        Sgn(typeName, [TVar q1, TVar q2, ...])
      where the variables are exactly the quantified variables, in order. *)
  let is_promotable type_name (ctor: xtor) : bool =
    let no_existentials = (ctor.existentials = []) in
    let only_producer_args =
      List.for_all (Base.is_producer) ctor.argument_types in
    let canonical_result =
      match ctor.main with
        Sgn (name, args) when Path.equal name type_name ->
          List.length args = List.length ctor.quantified &&
          List.for_all2 (fun arg (qvar, _) ->
            match arg with TVar v -> Ident.equal v qvar | _ -> false
          ) args ctor.quantified
      | _ -> false
    in no_existentials && only_producer_args && canonical_result

  (* Check if a declaration can serve as a DataKind (if all constructors
    are promotable). Only data types are promotable. *)
  let is_dec_promotable (dec: dec) : bool =
    (Base.eq_polarity (polarity_of_data_sort dec.data_sort) Base.data_polarity) &&
    List.for_all (is_promotable dec.name) dec.xtors

  (* Helper to sequence result checks over a list *)
  let rec check_all f = function
      [] -> Ok () | x :: xs -> let* _ = f x in check_all f xs

  (* Helper to sequence result checks over two lists *)
  let rec check_all2 f xs ys =
    match xs, ys with
      [], [] -> Ok ()
    | x :: xs', y :: ys' -> let* _ = f x y in check_all2 f xs' ys'
    | _ -> Error (Arity_mismatch { kind = None; num_args = 0 })

  (* The promoted definition that a call in a type refers to *)
  let promoted_fn (f: Path.t) (num_args: int)
      : (Promoted.fn, kind_error) result =
    match Promoted.find f with
      Some (Ok fn) when List.length fn.params = num_args -> Ok fn
    | Some (Ok fn) ->
        Error (Arity_mismatch { kind = Some (of_kind fn.result); num_args })
    | Some (Error reason) -> Error (Not_a_type_function (f, reason))
    | None -> Error (Not_a_type_function (f, "it is not a definition"))

  (* Every call in a type is the call of a promoted definition *)
  let rec check_calls (t: typ) : (unit, kind_error) result =
    match t with
      PromotedFun (f, args) ->
        let* _ = promoted_fn f (List.length args) in
        check_all check_calls args
    | Sgn (_, args) | PromotedCtor (_, _, args) | TApp (_, args) ->
        check_all check_calls args
    | Arrow (t1, t2) | Forall (_, t1, t2) -> check_all check_calls [t1; t2]
    | Dest t' -> check_calls t'
    | Base _ | Ext _ | TVar _ | TMeta _ -> Ok ()

  (* Check if a type is a valid kind (can classify types) *)
  let rec valid_kind (ctx: context) (t: typ) : (unit, kind_error) result =
    match t with
      Base _ -> Ok ()
    | Arrow (k1, k2) -> let* _ = valid_kind ctx k1 in valid_kind ctx k2
    | Sgn (name, args) ->
        let* kind =
          path_find name ctx.data_kinds (Not_a_promoted_type name) in
        let* _ = check_all (valid_kind ctx) args in
        let rec arity k =
          match k with Arrow (_, r) -> 1 + arity r | _ -> 0 in
        (match kind, args with
          Base _, [] -> Ok ()
        | Arrow _, _ when List.length args <= arity kind -> Ok ()
        | _, [] -> Ok ()
        | _, _ -> Error (Arity_mismatch {
          kind = Some kind; num_args = List.length args }))
    | TVar v ->
        let* k = ident_find v ctx.typ_vars (Unbound_type_variable v) in
        valid_kind ctx k
    | TMeta v ->
        let* k = ident_find v ctx.typ_vars (Unbound_meta_variable v) in
        valid_kind ctx k
    | _ -> Error (Invalid_kind t)

  (* Infer the kind of a type *)
  let rec infer_kind (ctx: context) (t: typ) : (typ, kind_error) result =
    match t with
      Base _ -> Ok t
    | Ext _ -> Ok (as_typ Base.data_polarity)
    | TVar v -> ident_find v ctx.typ_vars (Unbound_type_variable v)
    | TMeta v ->
        (match Ident.find_opt v ctx.subst with
          Some t' -> infer_kind ctx t'
        | None -> ident_find v ctx.typ_vars (Unbound_meta_variable v))
    | TApp (head, args) ->
        let* kind = infer_kind ctx head in
        apply_args ctx kind args
    | Arrow (t1, t2) ->
        let* k1 = infer_kind ctx t1 in
        let* k2 = infer_kind ctx t2 in
        (* Arrow types at the kind level: both must be valid kinds *)
        let* _ = valid_kind ctx k1 in
        let* _ = valid_kind ctx k2 in
        Ok (as_typ Base.code_polarity) (* Arrow types are negative *)
    | Forall (x, k, body) ->
        (* ∀(x: k). body : - when body : - under x: k *)
        let* _ = valid_kind ctx k in
        let ctx' = { ctx with typ_vars = Ident.add x k ctx.typ_vars } in
        let* _ = check_kind ctx' body (as_typ Base.code_polarity) in
        Ok (as_typ Base.code_polarity)
    | Sgn (name, args) ->
        let* dec = path_find name ctx.decs (Unknown_data_type name) in
        let full_kind = List.fold_right (fun k acc ->
          Arrow (k, acc)
        ) dec.param_kinds (data_sort_as_typ dec.data_sort)
        in
        apply_args ctx full_kind args
    | PromotedCtor (data_name, ctor_name, args) ->
        let key = Path.access data_name (Path.basename ctor_name) in
        let* info =
          path_find key ctx.promoted_ctors
            (Unknown_promoted_ctor (data_name, ctor_name)) in
        let num_quantified = List.length info.quantified in
        let num_kind_args = List.length info.arg_kinds in
        let expected_args = num_quantified + num_kind_args in
        if List.length args <> expected_args then
          Error (Arity_mismatch {
            kind = Some info.result_kind; num_args = List.length args })
        else
          let type_args = List.filteri (fun i _ -> i < num_quantified) args in
          let kind_args = List.filteri (fun i _ -> i >= num_quantified) args in
          let ty_subst =
            List.fold_left2 (fun s (v, _) t -> Ident.add v t s)
              Ident.emptytbl info.quantified type_args
          in
          let* _ = check_all2 (fun (_, expected_kind) arg ->
            let expected_kind' = apply_fresh_subst ty_subst expected_kind in
            check_kind ctx arg expected_kind'
          ) info.quantified type_args in
          let subst_arg_kinds =
            List.map (apply_fresh_subst ty_subst) info.arg_kinds in
          let* _ = check_all2 (fun expected_kind arg ->
            check_kind ctx arg expected_kind
          ) subst_arg_kinds kind_args in
          let subst_result = apply_fresh_subst ty_subst info.result_kind in
          Ok subst_result
    | PromotedFun (f, args) ->
        let* fn = promoted_fn f (List.length args) in
        let* _ = check_all2 (fun (_, kind) arg ->
          check_kind ctx arg (of_kind kind)
        ) fn.params args in
        Ok (of_kind fn.result)
    | Dest tty ->
        infer_kind ctx tty

  (* Apply type arguments to a kind, returning the resulting kind *)
  and apply_args (ctx: context) (kind: typ) (args: typ list)
      : (typ, kind_error) result =
    match kind, args with
      k, [] -> Ok k
    | Arrow (param_kind, result_kind), arg :: rest ->
        let* _ = check_kind ctx arg param_kind in
        apply_args ctx result_kind rest
    | _, extra_args -> Error (Too_many_arguments { kind; extra_args })

  (* Check that a type has the expected kind, whatever the usages in the kinds *)
  and check_kind (ctx: context) (t: typ) (expected_kind: typ)
      : (unit, kind_error) result =
    let* inferred_kind = infer_kind ctx t in
    if equiv ctx.subst (plain_kind inferred_kind) (plain_kind expected_kind)
    then Ok ()
    else Error (Kind_mismatch {
      expected = expected_kind; actual = inferred_kind; in_type = t })

  and is_inhabitable (ctx: context) (t: typ) : bool =
    match infer_kind ctx t with
      Ok (Base p) ->
        let p = Base.with_usage Unr p in
        List.exists (Base.eq_polarity p) Base.polarities
    | Ok _ | Error _ -> false

  (* Check that a constructor or destructor is well-kinded *)
  let check_xtor_well_kinded
        (ctx: context) (ds: data_sort) (xtor: xtor) : bool =
      let ty_ctx =
      List.fold_left (fun acc (v, k) ->
          { acc with typ_vars = Ident.add v k acc.typ_vars }
        ) ctx (xtor.quantified @ xtor.existentials)
    in
    (* kinds_valid && args_valid && result_valid *)
    List.for_all (fun (_, k) ->
      Result.is_ok (valid_kind ty_ctx k)
    ) (xtor.quantified @ xtor.existentials) &&
    List.for_all (fun ct ->
      (* Argument types must be inhabitable (kind + or -) *)
      is_inhabitable ty_ctx (strip_chirality ct)
    ) xtor.argument_types &&
    Result.is_ok (check_kind ty_ctx xtor.main (data_sort_as_typ ds))

  (* Check that a declaration is well-kinded *)
  let check_dec_well_kinded (ctx: context) (dec: dec) : bool =
    let param_kinds_valid =
      List.for_all (fun k ->
        Result.is_ok (valid_kind ctx k)
      ) dec.param_kinds in
    let ctors_valid =
      List.for_all (check_xtor_well_kinded ctx dec.data_sort) dec.xtors in
    param_kinds_valid && ctors_valid

  (* Build PromotedCtorInfo for a promotable constructor *)
  let build_promoted_ctor_info (ctor: xtor) : promoted_ctor_info =
    { quantified = ctor.quantified
    ; arg_kinds = List.map strip_chirality ctor.argument_types
    ; result_kind = ctor.main
    }

  (* Build promoted constructor entries for a declaration (only if all
    ctors are promotable) *)
  let build_promoted_ctors (d: dec) : (Path.t * promoted_ctor_info) list =
    if is_dec_promotable d then
      List.map (fun (c: xtor) ->
        (Path.access d.name (Path.basename c.name), build_promoted_ctor_info c)
      ) d.xtors
    else []

  (* Compute the kind of a data type from its param_kinds *)
  let data_kind_from_param_kinds (param_kinds: typ list) : typ =
    List.fold_right (fun k acc ->
      Arrow (k, acc)
    ) param_kinds (as_typ Base.data_polarity)

  let is_abstract (ctx: context) (name: Path.t) : bool =
    List.exists (Path.equal name) ctx.abstract

  (* Add a declaration to the context *)
  let add_dec (ctx: context) (dec: dec) : context =
    let new_decs = Path.add dec.name dec ctx.decs in
    let is_prom = is_dec_promotable dec && not (is_abstract ctx dec.name) in
    let new_data_kinds =
      if is_prom then
        let kind = data_kind_from_param_kinds dec.param_kinds in
        Path.add dec.name kind ctx.data_kinds
      else ctx.data_kinds
    in
    let new_promoted_ctors =
      List.fold_left (fun acc (k, v) ->
        Path.add k v acc
      ) ctx.promoted_ctors (build_promoted_ctors dec)
    in
    { ctx with
      decs = new_decs
    ; data_kinds = new_data_kinds
    ; promoted_ctors = new_promoted_ctors
    }

  (* Add a declaration to the context, checking well-kindedness and promoting
    as data kind, if possible *)
  let add_declaration (ctx: context) (dec: dec) : context option =
    let temp_ctx = { ctx with decs = Path.add dec.name dec ctx.decs } in
    if not (check_dec_well_kinded temp_ctx dec) then None
    else Some (add_dec ctx dec)

  (* Add multiple declarations in sequence *)
  let add_declarations (ctx: context) (decs: dec list) : context option =
    List.fold_left (fun ctx_opt dec ->
      Option.bind ctx_opt (fun ctx -> add_declaration ctx dec)
    ) (Some ctx) decs

  (* Add mutually recursive declarations *)
  let add_declarations_recursive (ctx: context) (decs: dec list) : context option =
    let temp_ctx = List.fold_left add_dec ctx decs in
    let all_valid = List.for_all (check_dec_well_kinded temp_ctx) decs in
    if not all_valid then None
    else Some temp_ctx

  (* Type variables as metas, recorded in metas. What a variable stands for
    is open, so a constructor is only excluded by a clash between the types
    around it. The same holds for an abstract type. bound: the variables of
    enclosing ∀ types, which stay. *)
  let rec vars_to_metas ?(abstract: Path.t -> bool = fun _ -> false)
      (metas: Ident.t Ident.tbl ref) (bound: Ident.t list) (t: typ) : typ =
    let go = vars_to_metas ~abstract metas bound in
    match t with
      TVar v when List.exists (Ident.equal v) bound -> t
    | TVar v ->
        (match Ident.find_opt v !metas with
          Some m -> TMeta m
        | None ->
            let m = Ident.mk (Ident.name v) in
            metas := Ident.add v m !metas;
            TMeta m)
    | TMeta _ -> t
    | TApp (head, args) -> app (go head) (List.map go args)
    | Arrow (t1, t2) -> Arrow (go t1, go t2)
    | Sgn (n, _) when abstract n -> TMeta (Ident.fresh ())
    | Sgn (n, args) -> Sgn (n, List.map go args)
    | PromotedCtor (d, c, args) -> PromotedCtor (d, c, List.map go args)
    | PromotedFun (f, args) -> PromotedFun (f, List.map go args)
    | Forall (x, k, body) ->
        Forall (x, go k, vars_to_metas ~abstract metas (x :: bound) body)
    | _ -> t

  (* Check if a constructor is reachable given scrutinee type arguments.
     It is, as long as a stuck call, a type variable or an abstract type
     leaves that open. *)
  let is_xtor_reachable (ctx: context) (dec: dec) (xtor: xtor) (scrutinee_args: typ list)
      : subst option =
    let _, fresh_subst = freshen_meta xtor.quantified in
    let fresh_result = apply_fresh_subst fresh_subst xtor.main in
    let metas = ref Ident.emptytbl in
    let abstract = is_abstract ctx in
    let scrutinee_type =
      Sgn (dec.name,
        List.map (vars_to_metas ~abstract metas []) scrutinee_args) in
    unify_with (fun _ _ -> true) fresh_result scrutinee_type Ident.emptytbl

  (* Check exhaustivity: all reachable constructors must be covered *)
  let check_exhaustive
      (ctx: context) (d: dec) (scrutinee_args: typ list) (covered_ctors: Path.t list)
      : Path.t list =
    List.filter_map (fun (x: xtor) ->
      if not (List.exists (Path.equal x.name) covered_ctors) &&
         Option.is_some (is_xtor_reachable ctx d x scrutinee_args)
      then Some x.name
      else None
    ) d.xtors

  (** Instantiate a declaration with concrete type arguments.
      Filters xtors to only those that are reachable at this instantiation.
      For example, if we have a GADT:

        data Expr: + -> + where
          IntLit(n: Prd Int) : Expr(Int)
          BoolLit(b: Prd Bool) : Expr(Bool)
      
      Then instantiate_dec expr_dec (Int)  would only include IntLit.
  *)
  let instantiate_dec (dec: dec) (type_args: typ list) : dec =
    (* Collect all TMeta identifiers in a type *)
    let rec collect_metas acc t =
      match t with
        TMeta m -> m :: acc
      | TVar _ | Base _ | Ext _ -> acc
      | TApp (head, args) -> List.fold_left collect_metas acc (head :: args)
      | Arrow (t1, t2) -> collect_metas (collect_metas acc t1) t2
      | Sgn (_, args) -> List.fold_left collect_metas acc args
      | PromotedCtor (_, _, args) -> List.fold_left collect_metas acc args
      | PromotedFun (_, args) -> List.fold_left collect_metas acc args
      | Forall (_, k, body) -> collect_metas (collect_metas acc k) body
      | Dest t -> collect_metas acc t
    in
    (* Instantiate a single xtor with a substitution derived from unification.
      For GADTs, xtor.quantified may have different length than type_args,
      so we use the substitution from unifying xtor.main with the target type.
      
      fresh_quant_metas/fresh_exist_metas: the fresh metas created from xtor.quantified/existentials. 
      Only those that still appear in the instantiated types become existentially bound. *)
    let instantiate_xtor (xtor: xtor) ((fresh_quant_metas, fresh_exist_metas): (Ident.t * typ) list * (Ident.t * typ) list) (xtor_subst: subst) : xtor =
      let inst_args = List.map (chiral_map (apply_fresh_subst xtor_subst)) xtor.argument_types in
      let inst_main = apply_fresh_subst xtor_subst xtor.main in
      (* Only keep fresh metas that still appear in the instantiated types *)
      let all_metas = 
        collect_metas (List.fold_left (fun acc ct -> collect_metas acc (strip_chirality ct)) [] inst_args) inst_main in
      let remaining_quant = List.filter (fun (m, _) ->
        List.exists (Ident.equal m) all_metas
      ) fresh_quant_metas in
      let remaining_exist = List.filter (fun (m, _) ->
        List.exists (Ident.equal m) all_metas
      ) fresh_exist_metas in
      { name = xtor.name
      ; quantified = []  (* No longer quantified after instantiation *)
      ; existentials = remaining_quant @ remaining_exist  (* Fresh metas from both become existential *)
      ; argument_types = inst_args
      ; main = inst_main
      ; original_index = xtor.original_index  (* Preserve for consistent tag dispatch *)
      }
    in
    (* For GADT filtering, convert TVars in type_args to fresh metas so they can
      unify. This allows filtering like: vec{a}{succ(k)} excludes nil because
      succ(k) can never unify with zero, even though a and k are polymorphic.
      
      We maintain a mapping from generated metas back to original types so we
      can build the correct instantiation substitution. *)
    let tvar_to_meta = ref Ident.emptytbl in
    let meta_type_args = List.map (vars_to_metas tvar_to_meta []) type_args in
    let meta_scrutinee = Sgn (dec.name, meta_type_args) in
    (* Build reverse mapping: meta -> original TVar *)
    let meta_to_tvar = Ident.of_list
      (List.map (fun (v, m) -> (m, TVar v)) (Ident.to_list !tvar_to_meta)) in
    let reachable_xtors = 
      List.filter_map (fun (xtor: xtor) ->
        (* Check if xtor's main type can unify with the scrutinee type.
          Freshen ALL type params (both quantified and existentials) to metas. *)
        let all_params = xtor.quantified @ xtor.existentials in
        let fresh_all_metas, fresh_subst = freshen_meta all_params in
        let fresh_quant_metas = List.filteri (fun i _ -> i < List.length xtor.quantified) fresh_all_metas in
        let fresh_exist_metas = List.filteri (fun i _ -> i >= List.length xtor.quantified) fresh_all_metas in
        let fresh_main = apply_fresh_subst fresh_subst xtor.main in
        (* A constructor that a stuck call neither admits nor excludes stays *)
        let result =
          unify_with (fun _ _ -> true) fresh_main meta_scrutinee Ident.emptytbl in
        match result with
          Some unified_subst -> 
            (* Compose: fresh_subst maps original vars to metas,
              unified_subst maps those metas to types (possibly containing 
              metas from meta_scrutinee). We need to convert those back to TVars. *)
            let resolve_meta t = apply_fresh_subst meta_to_tvar (apply_subst unified_subst t) in
            let combined_subst = Ident.map_tbl resolve_meta fresh_subst in
            Some (instantiate_xtor xtor (fresh_quant_metas, fresh_exist_metas) combined_subst)
        | None -> None
      ) dec.xtors
    in
    { name = dec.name
    ; data_sort = dec.data_sort
    ; usage = dec.usage
    ; param_kinds = []  (* No more params after instantiation *)
    ; type_args = type_args  (* Store the instantiation arguments *)
    ; xtors = reachable_xtors
    }

  (* Primitives *)

  (* This is (). *)
  let unit_ctor =
    { name = Prim.the_unit_sym
    ; quantified = []
    ; existentials = []
    ; argument_types = []
    ; main = Sgn (Prim.unit_sym, [])
    ; original_index = 0
    }

  let unit_dec =
    { name = Prim.unit_sym
    ; data_sort = Data
    ; usage = Unr
    ; param_kinds = []
    ; type_args = []
    ; xtors = [unit_ctor]
    }
  
  let unit_sgn = Sgn (Prim.unit_sym, [])

  (* fun[a, b] is the negative (codata) function type.
    apply destructor takes: (continuation: Cns b, arg: Prd a)
    Order: [Cns b; Prd a] = [continuation; argument] *)
  let arrow_xtor (dtor: Path.t) (sym: Path.t) =
    let a = Ident.mk "a" in
    let b = Ident.mk "b" in
    { name = dtor
    ; quantified =
      [ (a, as_typ Base.data_polarity)
      ; (b, as_typ Base.code_polarity)
      ]
    ; existentials = []
    ; argument_types =
        (* Order: [Cns b; Prd a] = [continuation; argument] *)
        [ cns (TVar b)
        ; prd (TVar a)
        ]
    ; main = Sgn (sym, [TVar a; TVar b])
    ; original_index = 0
    }

  let apply_xtor = arrow_xtor Prim.apply_sym Prim.fun_sym
  
  let fun_dec =
    { name = Prim.fun_sym
    ; data_sort = Codata
    ; usage = Unr
    ; param_kinds = [as_typ Base.data_polarity; as_typ Base.code_polarity]
    ; type_args = []  (* Uninstantiated *)
    ; xtors = [ apply_xtor ]
    }

  let fun_sgn a b = Sgn (Prim.fun_sym, [a; b])

  (* lolli[a, b] is the one-shot function type: like fun, but its values are
    linear, so they can hold linear values *)
  let call_xtor = arrow_xtor Prim.call_sym Prim.lolli_sym

  let lolli_dec =
    { fun_dec with name = Prim.lolli_sym; usage = Lin; xtors = [ call_xtor ] }

  let lolli_sgn a b = Sgn (Prim.lolli_sym, [a; b])

  (* The function type whose values have the given usage *)
  let arrow_sgn (u: use) a b =
    if u = Lin then lolli_sgn a b else fun_sgn a b

  (* Usage of its values, domain and codomain of a function type *)
  let as_arrow (t: typ) : (use * typ * typ) option =
    match t with
      Sgn (s, [dom; cod]) when Path.equal s Prim.fun_sym -> Some (Unr, dom, cod)
    | Sgn (s, [dom; cod]) when Path.equal s Prim.lolli_sym -> Some (Lin, dom, cod)
    | _ -> None

  (* raise[a] is the positive (data) type wrapping a negative.
    thunk constructor takes: (producer of a) - the wrapped codata value *)
  let thunk_xtor =
    let a = Ident.mk "a" in
    { name = Prim.thunk_sym
    ; quantified = [ (a, as_typ Base.code_polarity) ]
    ; existentials = []
    ; argument_types = [ prd (TVar a) ]  (* Lhs a = producer *)
    ; main = Sgn (Prim.raise_sym, [TVar a])
    ; original_index = 0
    }
  
  let raise_dec =
    { name = Prim.raise_sym
    ; data_sort = Data
    ; usage = Unr
    ; param_kinds = [as_typ Base.code_polarity]
    ; type_args = []  (* Uninstantiated *)
    ; xtors = [ thunk_xtor ]
    }
  
  let raise_sgn a = Sgn (Prim.raise_sym, [a])

  (* lower[a] is the negative (codata) type wrapping a positive.
    return destructor takes: (continuation: Cns a) - where to send the value *)
  let return_xtor =
    let a = Ident.mk "a" in
    { name = Prim.return_sym
    ; quantified = [ (a, as_typ Base.data_polarity) ]
    ; existentials = []
    ; argument_types = [ cns (TVar a) ]  (* Rhs a = consumer *)
    ; main = Sgn (Prim.lower_sym, [TVar a])
    ; original_index = 0
    }

  let lower_dec =
    { name = Prim.lower_sym
    ; data_sort = Codata
    ; usage = Unr
    ; param_kinds = [as_typ Base.data_polarity]
    ; type_args = []  (* Uninstantiated *)
    ; xtors = [ return_xtor ]
    }

  let lower_sgn a = Sgn (Prim.lower_sym, [a])

  (* The empty context has the primitive declarations *)
  let empty_context : context =
    add_declarations
      { subst = Ident.emptytbl
      ; decs = Path.emptytbl
      ; data_kinds = Path.emptytbl
      ; promoted_ctors = Path.emptytbl
      ; typ_vars = Ident.emptytbl
      ; abstract = []
      } 
      [ unit_dec; fun_dec; lolli_dec; raise_dec; lower_dec ]
    |> Option.get 

end