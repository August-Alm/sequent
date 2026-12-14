(**
  module: Melcore.Terms
  description: Abstract syntax for the Melcore language.
*)

open Common.External
open Common.Identifiers
open Common.Uses
open Types.MelcoreTypes

(* In the surface language, the variable of a ∀ type stays inside of it.
  The checkers below build ∀ types with an unknown for the body. *)
let unify_with undecided = unify_with ~scoped:true undecided
let unify t1 t2 sbs = unify_with (fun _ _ -> false) t1 t2 sbs

type var = Ident.t
type sym = Path.t
type span = Common.Diagnostic.span

type term =
  (* n, true, false *)
    Lit of ext_value
  (* t + u, t == u, t && u, ...: a builtin operator on two operands *)
  | Binop of binop * term * term
  (* not(t) *)
  | Unop of unop * term
  (* x *)
  | Var of var
  (* name; reference to top-level definition *)
  | Sym of sym
  (* t(u) *)
  | App of term * term
  (* t{ty} *)
  | Ins of term * typ
  (* fun x => t or fun(x: a) => t; with =o a one-shot function (Lin) *)
  | Lam of use * var * (typ option) * term
  (* all {a: k} t *)
  | All of (var * typ) * term
  (* let x = t in u or let x: a = t in u *)
  | Let of var * (typ option) * term * term
  (* match t with { branches } *)
  | Match of term * (branch list)
  (* new { branches } or new ty { branches }*)
  | New of (typ option) * (branch list)
  (* ctor{ai's}(ti's); type and term arguments;
    first path is type name, second path is ctor name *)
  | Ctor of sym * sym * (typ list) * (term list)
  (* dtor{ai's}(ti's); type and term arguments;
    first path is type name, second path is dtor name *)
  | Dtor of sym * sym * (typ list) * (term list)
  (* if t then u else v *)
  | If of term * term * term
  (* alloc{a}() *)
  | Alloc of typ
  (* fill(d)(t) *)
  | Fill of term * term
  (* let (di) = d @ ctor{ai} in t *)
  (* Second paranthesis is type name, ctor name, type arguments *)
  | Unfold of (var list) * term * (sym * sym * (typ list)) * term
  (* update t with { (d) => u } *)
  | Update of term * var * term
  (* compose(t)(u) *)
  | Compose of term * term
  (* finalize(t) *)
  | Finalize of term
  (* Unsafe.take{a}(p): the value of type a that was put at address p, which
    then holds none *)
  | Take of (typ option) * term
  (* Unsafe.put(p)(t): the value t goes to the two words at address p *)
  | Put of term * term
  (* Unsafe.abort{a}(t): the program ends with status t; of any type a *)
  | Abort of (typ option) * term
  (* Unsafe.cast{a}(t): t as a value of type a, which is the type of t where
    nothing is sealed *)
  | Cast of (typ option) * term
  (* The C function called with ints and floats *)
  | Extern of c_function * term list
  (* t, which is at this place of the source. An error in t is there,
    unless a part of t around the error has a place of its own. *)
  | At of span * term
  (* What could not be made a term, with the report of that *)
  | Invalid of Common.Diagnostic.t

and branch =
  (* xtor(ti's) => t; type and term arguments, and return. The place of t
    is that of the pattern. *)
  sym * var list * var list * term

(* The term without the places around it *)
let rec bare (tm: term) : term =
  match tm with At (_, t) -> bare t | _ -> tm

let place (tm: term) : span option =
  match tm with At (span, _) -> Some span | _ -> None

(* Typed terms: AST with type annotations *)
type typed_term =
    TypedLit of ext_value
  | TypedBinop of binop * typed_term * typed_term
  | TypedUnop of unop * typed_term
  | TypedVar of var * typ
  | TypedSym of sym * typ
  | TypedApp of typed_term * typed_term * typ
  (* trm, t, k, ty -- trm{t: k} : ty *)
  | TypedIns of typed_term * typ * typ * typ
  | TypedLam of var * typ * typed_term * typ
  (* (a, k), trm, ty -- Λa:k.trm : ty *)
  | TypedAll of (var * typ) * typed_term * typ
  | TypedLet of var * typed_term * typed_term * typ
  | TypedMatch of typed_term * typed_clause list * typ
  | TypedNew of typed_clause list * typ
  | TypedCtor of sym * sym * typ list * typed_term list * typ
  | TypedDtor of sym * sym * typ list * typed_term list * typ
  | TypedIf of typed_term * typed_term * typed_term * typ
  (* Destination primitives *)
  | TypedAlloc of typ * typ  (* inner type, result type = lack(a)(dest(a)) *)
  | TypedFill of typed_term * typed_term * typ  (* d, t, unit *)
  | TypedUnfold of var list * typed_term * (sym * sym * typ list) * typed_term * typ
  | TypedUpdate of typed_term * var * typed_term * typ
  | TypedCompose of typed_term * typed_term * typ
  | TypedFinalize of typed_term * typ
  | TypedTake of typed_term * typ  (* p, type of the value *)
  | TypedPut of typed_term * typed_term * typ  (* p, t, unit *)
  | TypedAbort of typed_term * typ  (* status, type of the term *)
  | TypedCast of typed_term * typ  (* t, type of the term *)
  | TypedExtern of c_function * typed_term list

and typed_clause =
  sym * var list * var list * typed_term

let get_type (tm: typed_term) : typ =
  match tm with
    TypedLit v -> Ext (type_of v)
  | TypedBinop (op, _, _) -> let (_, _, result) = binop_type op in Ext result
  | TypedUnop (op, _) -> Ext (snd (unop_type op))
  | TypedVar (_, ty) -> ty
  | TypedSym (_, ty) -> ty
  | TypedApp (_, _, ty) -> ty
  | TypedIns (_, _, _, ty) -> ty
  | TypedLam (_, _, _, ty) -> ty
  | TypedAll (_, _, ty) -> ty
  | TypedLet (_, _, _, ty) -> ty
  | TypedMatch (_, _, ty) -> ty
  | TypedNew (_, ty) -> ty
  | TypedCtor (_, _, _, _, ty) -> ty
  | TypedDtor (_, _, _, _, ty) -> ty
  | TypedIf (_, _, _, ty) -> ty
  | TypedAlloc (_, ty) -> ty
  | TypedFill (_, _, ty) -> ty
  | TypedUnfold (_, _, _, _, ty) -> ty
  | TypedUpdate (_, _, _, ty) -> ty
  | TypedCompose (_, _, ty) -> ty
  | TypedFinalize (_, ty) -> ty
  | TypedTake (_, ty) -> ty
  | TypedPut (_, _, ty) -> ty
  | TypedAbort (_, ty) -> ty
  | TypedCast (_, ty) -> ty
  | TypedExtern (f, _) -> Ext f.result

(** Apply f to every type annotation of a typed term *)
let rec map_types (f: typ -> typ) (tm: typed_term) : typed_term =
  let go = map_types f in
  let go_typ = f in
  let go_clause (xtor_name, ty_vars, tm_vars, body) =
    (xtor_name, ty_vars, tm_vars, go body)
  in
  match tm with
    TypedLit v -> TypedLit v
  | TypedBinop (op, t1, t2) -> TypedBinop (op, go t1, go t2)
  | TypedUnop (op, t) -> TypedUnop (op, go t)
  | TypedVar (x, ty) -> TypedVar (x, go_typ ty)
  | TypedSym (path, ty) -> TypedSym (path, go_typ ty)
  | TypedApp (f, arg, ty) -> TypedApp (go f, go arg, go_typ ty)
  | TypedIns (t, ty_arg, k, ty) -> TypedIns (go t, go_typ ty_arg, k, go_typ ty)
  | TypedLam (x, a, body, ty) -> TypedLam (x, go_typ a, go body, go_typ ty)
  | TypedAll ((x, k), body, ty) -> TypedAll ((x, k), go body, go_typ ty)
  | TypedLet (x, t1, t2, ty) -> TypedLet (x, go t1, go t2, go_typ ty)
  | TypedMatch (scrut, branches, ty) ->
      TypedMatch (go scrut, List.map go_clause branches, go_typ ty)
  | TypedNew (branches, ty) ->
      TypedNew (List.map go_clause branches, go_typ ty)
  | TypedCtor (d, c, ty_args, args, ty) ->
      TypedCtor (d, c, List.map go_typ ty_args, List.map go args, go_typ ty)
  | TypedDtor (d, c, ty_args, args, ty) ->
      TypedDtor (d, c, List.map go_typ ty_args, List.map go args, go_typ ty)
  | TypedIf (cond, then_br, else_br, ty) ->
      TypedIf (go cond, go then_br, go else_br, go_typ ty)
  | TypedAlloc (a, ty) -> TypedAlloc (go_typ a, go_typ ty)
  | TypedFill (d, t, ty) -> TypedFill (go d, go t, go_typ ty)
  | TypedUnfold (dvars, d, (data, ctor, ty_args), body, ty) ->
      TypedUnfold (dvars, go d, (data, ctor, List.map go_typ ty_args), go body, go_typ ty)
  | TypedUpdate (t, dvar, u, ty) -> TypedUpdate (go t, dvar, go u, go_typ ty)
  | TypedCompose (t, u, ty) -> TypedCompose (go t, go u, go_typ ty)
  | TypedFinalize (t, ty) -> TypedFinalize (go t, go_typ ty)
  | TypedTake (p, ty) -> TypedTake (go p, go_typ ty)
  | TypedPut (p, t, ty) -> TypedPut (go p, go t, go_typ ty)
  | TypedAbort (t, ty) -> TypedAbort (go t, go_typ ty)
  | TypedCast (t, ty) -> TypedCast (go t, go_typ ty)
  | TypedExtern (name, args) -> TypedExtern (name, List.map go args)

(** Apply f to the terms directly inside a typed term *)
let map_subterms (f: typed_term -> typed_term) (tm: typed_term) : typed_term =
  let clause (xtor, ty_vars, tm_vars, body) = (xtor, ty_vars, tm_vars, f body) in
  match tm with
    TypedLit _ | TypedVar _ | TypedSym _ | TypedAlloc _ -> tm
  | TypedBinop (op, t, u) -> TypedBinop (op, f t, f u)
  | TypedUnop (op, t) -> TypedUnop (op, f t)
  | TypedApp (t, u, ty) -> TypedApp (f t, f u, ty)
  | TypedIns (t, arg, k, ty) -> TypedIns (f t, arg, k, ty)
  | TypedLam (x, a, body, ty) -> TypedLam (x, a, f body, ty)
  | TypedAll (binder, body, ty) -> TypedAll (binder, f body, ty)
  | TypedLet (x, t, u, ty) -> TypedLet (x, f t, f u, ty)
  | TypedMatch (t, clauses, ty) -> TypedMatch (f t, List.map clause clauses, ty)
  | TypedNew (clauses, ty) -> TypedNew (List.map clause clauses, ty)
  | TypedCtor (d, c, tys, args, ty) -> TypedCtor (d, c, tys, List.map f args, ty)
  | TypedDtor (d, c, tys, args, ty) -> TypedDtor (d, c, tys, List.map f args, ty)
  | TypedIf (t, u, v, ty) -> TypedIf (f t, f u, f v, ty)
  | TypedFill (t, u, ty) -> TypedFill (f t, f u, ty)
  | TypedUnfold (vars, t, ctor, body, ty) ->
      TypedUnfold (vars, f t, ctor, f body, ty)
  | TypedUpdate (t, x, u, ty) -> TypedUpdate (f t, x, f u, ty)
  | TypedCompose (t, u, ty) -> TypedCompose (f t, f u, ty)
  | TypedFinalize (t, ty) -> TypedFinalize (f t, ty)
  | TypedTake (p, ty) -> TypedTake (f p, ty)
  | TypedPut (p, t, ty) -> TypedPut (f p, f t, ty)
  | TypedAbort (t, ty) -> TypedAbort (f t, ty)
  | TypedCast (t, ty) -> TypedCast (f t, ty)
  | TypedExtern (name, args) -> TypedExtern (name, List.map f args)

(** The terms directly inside a typed term *)
let subterms (tm: typed_term) : typed_term list =
  let found = ref [] in
  ignore (map_subterms (fun t -> found := t :: !found; t) tm);
  List.rev !found

(** Substitute type variables (Unbound) in all type annotations of a typed term.
    Used for type-level beta reduction: (Λa. body){ty_arg} -> body[ty_arg/a] *)
let subst_type_in_typed_term (sbs: subst) (tm: typed_term) : typed_term =
  map_types (apply_fresh_subst sbs) tm

(** Substitute a term variable with a typed term in a typed term.
    Used for term-level beta reduction: (λx. body) arg -> body[arg/x] *)
let rec subst_term_in_typed_term (x: Ident.t) (replacement: typed_term) (tm: typed_term) : typed_term =
  let go = subst_term_in_typed_term x replacement in
  let go_clause (xtor_name, ty_vars, tm_vars, body) =
    (* Don't substitute if x is shadowed by a term binding *)
    if List.exists (Ident.equal x) tm_vars then
      (xtor_name, ty_vars, tm_vars, body)
    else
      (xtor_name, ty_vars, tm_vars, go body)
  in
  match tm with
    TypedLit v -> TypedLit v
  | TypedBinop (op, t1, t2) -> TypedBinop (op, go t1, go t2)
  | TypedUnop (op, t) -> TypedUnop (op, go t)
  | TypedVar (y, ty) -> 
      if Ident.equal x y then replacement else TypedVar (y, ty)
  | TypedSym (path, ty) -> TypedSym (path, ty)
  | TypedApp (f, arg, ty) -> TypedApp (go f, go arg, ty)
  | TypedIns (t, ty_arg, k, ty) -> TypedIns (go t, ty_arg, k, ty)
  | TypedLam (y, a, body, ty) -> 
      if Ident.equal x y then tm  (* x is shadowed *)
      else TypedLam (y, a, go body, ty)
  | TypedAll ((a, k), body, ty) -> TypedAll ((a, k), go body, ty)
  | TypedLet (y, t1, t2, ty) ->
      let t1' = go t1 in
      if Ident.equal x y then TypedLet (y, t1', t2, ty)  (* x is shadowed in t2 *)
      else TypedLet (y, t1', go t2, ty)
  | TypedMatch (scrut, branches, ty) ->
      TypedMatch (go scrut, List.map go_clause branches, ty)
  | TypedNew (branches, ty) ->
      TypedNew (List.map go_clause branches, ty)
  | TypedCtor (d, c, ty_args, args, ty) ->
      TypedCtor (d, c, ty_args, List.map go args, ty)
  | TypedDtor (d, c, ty_args, args, ty) ->
      TypedDtor (d, c, ty_args, List.map go args, ty)
  | TypedIf (cond, then_br, else_br, ty) ->
      TypedIf (go cond, go then_br, go else_br, ty)
  | TypedAlloc (a, ty) -> TypedAlloc (a, ty)  (* no term variables to substitute *)
  | TypedFill (d, t, ty) -> TypedFill (go d, go t, ty)
  | TypedUnfold (dvars, d, ctor_info, body, ty) ->
      (* dvars shadow x in body *)
      if List.exists (Ident.equal x) dvars then
        TypedUnfold (dvars, go d, ctor_info, body, ty)
      else
        TypedUnfold (dvars, go d, ctor_info, go body, ty)
  | TypedUpdate (t, dvar, u, ty) ->
      let u' = if Ident.equal x dvar then u else go u in
      TypedUpdate (go t, dvar, u', ty)
  | TypedCompose (t, u, ty) -> TypedCompose (go t, go u, ty)
  | TypedFinalize (t, ty) -> TypedFinalize (go t, ty)
  | TypedTake (p, ty) -> TypedTake (go p, ty)
  | TypedPut (p, t, ty) -> TypedPut (go p, go t, ty)
  | TypedAbort (t, ty) -> TypedAbort (go t, ty)
  | TypedCast (t, ty) -> TypedCast (go t, ty)
  | TypedExtern (name, args) -> TypedExtern (name, List.map go args)

(** What can stand in for a variable: using it again evaluates nothing *)
let is_value (tm: typed_term) : bool =
  match tm with
    TypedVar _ | TypedLit _ | TypedLam _ | TypedAll _
  | TypedCtor (_, _, _, [], _) -> true
  | _ -> false

(** What evaluates nothing and can be written twice at no cost *)
let is_atom (tm: typed_term) : bool =
  match tm with TypedVar _ | TypedLit _ -> true | _ -> false

(** Normalize a typed term:
    - Beta-reduce term applications to weak head normal form (WHNF)
    - Strongly reduce type instantiations (recurse under all binders)
    - Inline let-bound values (variables, lambdas, foralls, literals)
    - Move the application to a variable or literal into the branches of
      an if or a match, where it may meet a lambda
    
    WHNF means we reduce until the head is not a redex, but don't reduce
    under term-level binders (lambdas). Type instantiations are reduced
    strongly because they don't have computational content. An argument
    that is not a value stays bound by a let: it is evaluated once.
*)
let rec normalize (tm: typed_term) : typed_term =
  (* First, normalize the head to expose any redexes *)
  match tm with
  (* Type instantiation: always reduce strongly *)
    TypedIns (f, ty_arg, k, result_ty) ->
      let f' = normalize f in
      (match f' with
        TypedAll ((tv, _k'), body, _forall_ty) ->
          (* (Λa. body){ty_arg} → body[ty_arg/a], then continue normalizing *)
          let sbs = Ident.add tv ty_arg Ident.emptytbl in
          let reduced = subst_type_in_typed_term sbs body in
          normalize reduced
      (* (let x = t in u){ty} → let x = t in u{ty} *)
      | TypedLet (x, t, u, _) ->
          TypedLet (x, t, normalize (TypedIns (u, ty_arg, k, result_ty)),
            result_ty)
      | _ ->
          (* Can't reduce further, but normalize under Ins for strong reduction *)
          TypedIns (f', ty_arg, k, result_ty))
  
  (* Term application: reduce to WHNF *)
  | TypedApp (f, arg, result_ty) ->
      let f' = normalize f in
      (match f' with
        TypedLam (x, _a, body, _fun_ty) ->
          (* (λx. body) arg → let x = arg in body, then continue normalizing *)
          normalize (TypedLet (x, arg, body, result_ty))
      (* (let x = t in u) arg → let x = t in u arg *)
      | TypedLet (x, t, u, _) ->
          TypedLet (x, t, normalize (TypedApp (u, arg, result_ty)), result_ty)
      (* Expose redex: (Λa. body){ty} arg → first type-instantiate *)
      | TypedIns (TypedAll ((tv, _k'), body, _forall_ty), ty_arg, _, _) ->
          let sbs = Ident.add tv ty_arg Ident.emptytbl in
          let inst_body = subst_type_in_typed_term sbs body in
          normalize (TypedApp (inst_body, arg, result_ty))
      (* (if c then t else u) x → if c then t x else u x *)
      | TypedIf (c, t, u, _) when is_atom arg ->
          TypedIf (c, normalize (TypedApp (t, arg, result_ty)),
            normalize (TypedApp (u, arg, result_ty)), result_ty)
      | TypedMatch (scrut, clauses, _) when is_atom arg ->
          TypedMatch (scrut, List.map (fun (xtor, ty_vars, tm_vars, body) ->
            (xtor, ty_vars, tm_vars,
             normalize (TypedApp (body, arg, result_ty)))
          ) clauses, result_ty)
      | _ ->
          (* Can't reduce head, return with normalized function and argument *)
          TypedApp (f', normalize arg, result_ty))
  
  (* Let: inline values to expose redexes *)
  | TypedLet (x, t1, t2, ty) ->
      let t1' = normalize t1 in
      if is_value t1' then
        (* Inline value and continue normalizing *)
        normalize (subst_term_in_typed_term x t1' t2)
      else TypedLet (x, t1', normalize t2, ty)
  
  (* For TypedAll, recurse into body for strong type reduction *)
  | TypedAll ((a, k), body, ty) ->
      TypedAll ((a, k), normalize body, ty)
  
  (* Lambda: don't reduce under binder for WHNF, but do normalize type instantiations *)
  | TypedLam (x, a, body, ty) ->
      (* Only normalize type-level stuff in body, not full reduction *)
      TypedLam (x, a, normalize_types_only body, ty)
  
  (* Other forms: already in WHNF, but normalize subterms for type instantiations *)
  | TypedLit _ -> tm
  | TypedVar _ -> tm
  | TypedSym _ -> tm
  | TypedBinop (op, t1, t2) -> TypedBinop (op, normalize t1, normalize t2)
  | TypedUnop (op, t) -> TypedUnop (op, normalize t)
  | TypedMatch (scrut, branches, ty) ->
      TypedMatch (normalize scrut, List.map normalize_clause branches, ty)
  | TypedNew (branches, ty) ->
      TypedNew (List.map normalize_clause branches, ty)
  | TypedCtor (d, c, ty_args, args, ty) ->
      TypedCtor (d, c, ty_args, List.map normalize args, ty)
  | TypedDtor (d, c, ty_args, args, ty) ->
      TypedDtor (d, c, ty_args, List.map normalize args, ty)
  | TypedIf (cond, then_br, else_br, ty) ->
      TypedIf (normalize cond, normalize then_br, normalize else_br, ty)
  | TypedAlloc (a, ty) -> TypedAlloc (a, ty)
  | TypedFill (d, t, ty) -> TypedFill (normalize d, normalize t, ty)
  | TypedUnfold (dvars, d, ctor_info, body, ty) ->
      TypedUnfold (dvars, normalize d, ctor_info, normalize body, ty)
  | TypedUpdate (t, dvar, u, ty) -> TypedUpdate (normalize t, dvar, normalize u, ty)
  | TypedCompose (t, u, ty) -> TypedCompose (normalize t, normalize u, ty)
  | TypedFinalize (t, ty) -> TypedFinalize (normalize t, ty)
  | TypedTake (p, ty) -> TypedTake (normalize p, ty)
  | TypedPut (p, t, ty) -> TypedPut (normalize p, normalize t, ty)
  | TypedAbort (t, ty) -> TypedAbort (normalize t, ty)
  | TypedCast (t, ty) -> TypedCast (normalize t, ty)
  | TypedExtern (name, args) -> TypedExtern (name, List.map normalize args)

and normalize_clause (xtor_name, ty_vars, tm_vars, body) =
  (xtor_name, ty_vars, tm_vars, normalize body)

(** Normalize only type instantiations, not term applications.
    Used under lambdas where we want strong type reduction but WHNF for terms. *)
and normalize_types_only (tm: typed_term) : typed_term =
  match tm with
    TypedIns (f, ty_arg, k, result_ty) ->
      let f' = normalize_types_only f in
      (match f' with
        TypedAll ((tv, _k'), body, _forall_ty) ->
          let sbs = Ident.add tv ty_arg Ident.emptytbl in
          let reduced = subst_type_in_typed_term sbs body in
          normalize_types_only reduced
      | _ -> TypedIns (f', ty_arg, k, result_ty))
  | TypedAll ((a, k), body, ty) ->
      TypedAll ((a, k), normalize_types_only body, ty)
  | TypedLam (x, a, body, ty) ->
      TypedLam (x, a, normalize_types_only body, ty)
  | TypedApp (f, arg, ty) ->
      TypedApp (normalize_types_only f, normalize_types_only arg, ty)
  | TypedLet (x, t1, t2, ty) ->
      TypedLet (x, normalize_types_only t1, normalize_types_only t2, ty)
  | TypedBinop (op, t1, t2) ->
      TypedBinop (op, normalize_types_only t1, normalize_types_only t2)
  | TypedUnop (op, t) ->
      TypedUnop (op, normalize_types_only t)
  | TypedMatch (scrut, branches, ty) ->
      TypedMatch (normalize_types_only scrut, 
        List.map (fun (x, tv, tm, b) -> (x, tv, tm, normalize_types_only b)) branches, ty)
  | TypedNew (branches, ty) ->
      TypedNew (List.map (fun (x, tv, tm, b) -> (x, tv, tm, normalize_types_only b)) branches, ty)
  | TypedCtor (d, c, ty_args, args, ty) ->
      TypedCtor (d, c, ty_args, List.map normalize_types_only args, ty)
  | TypedDtor (d, c, ty_args, args, ty) ->
      TypedDtor (d, c, ty_args, List.map normalize_types_only args, ty)
  | TypedIf (cond, then_br, else_br, ty) ->
      TypedIf (normalize_types_only cond, normalize_types_only then_br, 
        normalize_types_only else_br, ty)
  | TypedLit _ | TypedVar _ | TypedSym _ -> tm
  | TypedAlloc (a, ty) -> TypedAlloc (a, ty)
  | TypedFill (d, t, ty) ->
      TypedFill (normalize_types_only d, normalize_types_only t, ty)
  | TypedUnfold (dvars, d, ctor_info, body, ty) ->
      TypedUnfold (dvars, normalize_types_only d, ctor_info, normalize_types_only body, ty)
  | TypedUpdate (t, dvar, u, ty) ->
      TypedUpdate (normalize_types_only t, dvar, normalize_types_only u, ty)
  | TypedCompose (t, u, ty) ->
      TypedCompose (normalize_types_only t, normalize_types_only u, ty)
  | TypedFinalize (t, ty) -> TypedFinalize (normalize_types_only t, ty)
  | TypedTake (p, ty) -> TypedTake (normalize_types_only p, ty)
  | TypedPut (p, t, ty) ->
      TypedPut (normalize_types_only p, normalize_types_only t, ty)
  | TypedAbort (t, ty) -> TypedAbort (normalize_types_only t, ty)
  | TypedCast (t, ty) -> TypedCast (normalize_types_only t, ty)
  | TypedExtern (name, args) ->
      TypedExtern (name, List.map normalize_types_only args)

(* What a definition declares: all that other definitions see of it. The
  kind of a type parameter has its usage bound. *)
type def_sig =
  { type_params: (var * typ) list  (* type parameters with their kinds *)
  ; term_params: (var * typ) list  (* term parameters with their types *)
  ; return_type: typ
  }

(* Where a definition is in the source: its name with the modules around
  it, and the places of the name, of the types of its parameters and of the
  result type *)
type origin =
  { shown: string
  ; name_at: span
  ; params_at: (var * span) list
  ; result_at: span
  }

type term_def =
  { name: sym
  ; type_params: (var * typ) list  (* type parameters with their kinds *)
  ; term_params: (var * typ) list  (* term parameters with their types *)
  ; return_type: typ
  ; body: term
  ; origin: origin option
  }

type typed_term_def =
  { name: sym
  ; type_params: (var * typ) list
  ; term_params: (var * typ) list
  ; return_type: typ
  ; body: typed_term
  ; origin: origin option
  }

let normalize_def (def: typed_term_def) : typed_term_def =
  { def with body = normalize def.body }

type definitions = term_def Path.tbl
type typed_definitions = typed_term_def Path.tbl
type signatures = def_sig Path.tbl

let sig_of_def (def: term_def) : def_sig =
  { type_params = def.type_params
  ; term_params = def.term_params
  ; return_type = def.return_type
  }

(* The type of a definition where it is mentioned: ∀a1..an. t1 -> ... -> tm
  -> ret. Applied to some arguments, the definition holds them: that
  function is one-shot (-o) if one of them is linear, as usage says. *)
let reference_type (usage: typ -> use) (def: def_sig) : typ =
  let rec arrows holds_linear = function
      [] -> def.return_type
    | (_, arg_ty) :: rest ->
        arrow_sgn (if holds_linear then Lin else Unr) arg_ty
          (arrows (holds_linear || usage arg_ty = Lin) rest)
  in
  List.fold_right (fun (v, k) acc -> Forall (v, k, acc)) def.type_params
    (arrows false def.term_params)

(* A term with var applied to its variables, where they are bound and where
  they are used, path to the names it mentions (definitions, types and
  xtors) and ty to its types *)
let rec map_term (var: var -> var) (path: Path.t -> Path.t) (ty: typ -> typ)
    (tm: term) : term =
  let go = map_term var path ty in
  let branch (xtor, ty_vars, tm_vars, body) =
    (path xtor, List.map var ty_vars, List.map var tm_vars, go body) in
  match tm with
    Lit _ -> tm
  | Var x -> Var (var x)
  | Binop (op, t, u) -> Binop (op, go t, go u)
  | Unop (op, t) -> Unop (op, go t)
  | Sym p -> Sym (path p)
  | App (t, u) -> App (go t, go u)
  | Ins (t, a) -> Ins (go t, ty a)
  | Lam (u, x, ann, body) -> Lam (u, var x, Option.map ty ann, go body)
  | All ((a, k), body) -> All ((var a, ty k), go body)
  | Let (x, ann, t, u) -> Let (var x, Option.map ty ann, go t, go u)
  | Match (t, branches) -> Match (go t, List.map branch branches)
  | New (ann, branches) -> New (Option.map ty ann, List.map branch branches)
  | Ctor (d, c, tys, args) ->
      Ctor (path d, path c, List.map ty tys, List.map go args)
  | Dtor (d, c, tys, args) ->
      Dtor (path d, path c, List.map ty tys, List.map go args)
  | If (t, u, v) -> If (go t, go u, go v)
  | Alloc a -> Alloc (ty a)
  | Fill (t, u) -> Fill (go t, go u)
  | Unfold (vars, t, (d, c, tys), body) ->
      Unfold (List.map var vars, go t, (path d, path c, List.map ty tys),
        go body)
  | Update (t, x, u) -> Update (go t, var x, go u)
  | Compose (t, u) -> Compose (go t, go u)
  | Finalize t -> Finalize (go t)
  | Take (ann, p) -> Take (Option.map ty ann, go p)
  | Put (p, t) -> Put (go p, go t)
  | Abort (ann, t) -> Abort (Option.map ty ann, go t)
  | Cast (ann, t) -> Cast (Option.map ty ann, go t)
  | Extern (name, args) -> Extern (name, List.map go args)
  | At (span, t) -> At (span, go t)
  | Invalid _ -> tm

let rec map_typed_term (var: var -> var) (path: Path.t -> Path.t)
    (ty: typ -> typ) (tm: typed_term) : typed_term =
  let go = map_typed_term var path ty in
  let clause (xtor, ty_vars, tm_vars, body) =
    (path xtor, List.map var ty_vars, List.map var tm_vars, go body) in
  match tm with
    TypedLit _ -> tm
  | TypedBinop (op, t, u) -> TypedBinop (op, go t, go u)
  | TypedUnop (op, t) -> TypedUnop (op, go t)
  | TypedVar (x, a) -> TypedVar (var x, ty a)
  | TypedSym (p, a) -> TypedSym (path p, ty a)
  | TypedApp (t, u, a) -> TypedApp (go t, go u, ty a)
  | TypedIns (t, arg, k, a) -> TypedIns (go t, ty arg, ty k, ty a)
  | TypedLam (x, a, body, b) -> TypedLam (var x, ty a, go body, ty b)
  | TypedAll ((x, k), body, a) -> TypedAll ((var x, ty k), go body, ty a)
  | TypedLet (x, t, u, a) -> TypedLet (var x, go t, go u, ty a)
  | TypedMatch (t, clauses, a) ->
      TypedMatch (go t, List.map clause clauses, ty a)
  | TypedNew (clauses, a) -> TypedNew (List.map clause clauses, ty a)
  | TypedCtor (d, c, tys, args, a) ->
      TypedCtor (path d, path c, List.map ty tys, List.map go args, ty a)
  | TypedDtor (d, c, tys, args, a) ->
      TypedDtor (path d, path c, List.map ty tys, List.map go args, ty a)
  | TypedIf (t, u, v, a) -> TypedIf (go t, go u, go v, ty a)
  | TypedAlloc (a, b) -> TypedAlloc (ty a, ty b)
  | TypedFill (t, u, a) -> TypedFill (go t, go u, ty a)
  | TypedUnfold (vars, t, (d, c, tys), body, a) ->
      TypedUnfold
        (List.map var vars, go t, (path d, path c, List.map ty tys), go body,
         ty a)
  | TypedUpdate (t, x, u, a) -> TypedUpdate (go t, var x, go u, ty a)
  | TypedCompose (t, u, a) -> TypedCompose (go t, go u, ty a)
  | TypedFinalize (t, a) -> TypedFinalize (go t, ty a)
  | TypedTake (p, a) -> TypedTake (go p, ty a)
  | TypedPut (p, t, a) -> TypedPut (go p, go t, ty a)
  | TypedAbort (t, a) -> TypedAbort (go t, ty a)
  | TypedCast (t, a) -> TypedCast (go t, ty a)
  | TypedExtern (name, args) -> TypedExtern (name, List.map go args)

let map_params (ty: typ -> typ) (params: (var * typ) list) : (var * typ) list =
  List.map (fun (x, t) -> (x, ty t)) params

let map_sig (ty: typ -> typ) (s: def_sig) : def_sig =
  { type_params = map_params ty s.type_params
  ; term_params = map_params ty s.term_params
  ; return_type = ty s.return_type
  }

let map_def (var: var -> var) (path: Path.t -> Path.t) (ty: typ -> typ)
    (def: term_def) : term_def =
  let params = List.map (fun (x, t) -> (var x, ty t)) in
  { name = path def.name
  ; type_params = params def.type_params
  ; term_params = params def.term_params
  ; return_type = ty def.return_type
  ; body = map_term var path ty def.body
  ; origin = def.origin
  }

let map_typed_def (var: var -> var) (path: Path.t -> Path.t)
    (ty: typ -> typ) (def: typed_term_def) : typed_term_def =
  let params = List.map (fun (x, t) -> (var x, ty t)) in
  { name = path def.name
  ; type_params = params def.type_params
  ; term_params = params def.term_params
  ; return_type = ty def.return_type
  ; body = map_typed_term var path ty def.body
  ; origin = def.origin
  }

(* Paths for identifiers in the names of definitions, types and xtors *)
let subst_paths_sig (sub: Path.subst) : def_sig -> def_sig =
  map_sig (subst_paths sub)

let subst_paths_def (sub: Path.subst) : term_def -> term_def =
  map_def Fun.id (fun p -> Path.path p sub) (subst_paths sub)

let subst_paths_typed_def (sub: Path.subst)
    : typed_term_def -> typed_term_def =
  map_typed_def Fun.id (fun p -> Path.path p sub) (subst_paths sub)

(* A renaming that gives each variable it meets a new one of that name *)
let fresh_variables () : var -> var =
  let renamed = ref Ident.emptytbl in
  fun x ->
    match Ident.find_opt x !renamed with
      Some y -> y
    | None ->
        let y = Ident.mk (Ident.name x) in
        renamed := Ident.add x y !renamed;
        y

(* The definition with new variables, of terms and of types, for all of its
  own *)
let copy_def (def: term_def) : term_def =
  let var = fresh_variables () in
  map_def var Fun.id (rename_vars var) def

let copy_typed_def (def: typed_term_def) : typed_term_def =
  let var = fresh_variables () in
  map_typed_def var Fun.id (rename_vars var) def

(* Type checking context. The kind of a type variable in scope tells how
  its values may be used. *)
type tc_context =
  { tyctx: context                  (* Type-level context from MelcoreTypes *)
  ; term_vars: chiral_typ Ident.tbl (* Term variable types *)
  ; defs: signatures                (* Top-level definitions *)
  }

(* Create an initial tc_context from type declarations and the interfaces of
  the term definitions. abstract: the declarations that stand for types
  known by kind and usage only. *)
let make_tc_context ?(abstract: Path.t list = []) (type_defs: dec list)
    (term_defs: signatures) : tc_context =
  (* Build type-level context with declarations using add_declaration which 
     does kind checking and automatically handles promoted constructors.
     Fall back to add_dec if kind checking fails. *)
  let tyctx = List.fold_left (fun ctx dec ->
    match add_declaration ctx dec with
      Some ctx' -> ctx'
    | None -> add_dec ctx dec  (* Fall back without kind checking *)
  ) { empty_context with abstract } type_defs in
  { tyctx; term_vars = Ident.emptytbl; defs = term_defs }

(* ========================================================================= *)
(* Type Checking Errors                                                      *)
(* ========================================================================= *)

(* Why a term is expected to have a type *)
type reason =
    Result_declared               (* the definition declares its result *)
  | Annotated                     (* an annotation says so *)
  | Operand of string             (* of the operator of that name *)
  | Condition                     (* of an if *)
  | Branches                      (* another branch has that type *)
  | Argument of string option * int  (* of what is called, counted from 1 *)
  | Returned of string            (* by the destructor of that name *)

type check_error =
    UnboundVariable of var
  | UnboundSymbol of sym
  | UnboundDeclaration of sym
  | UnboundXtor of sym * sym
  | TypeMismatch of { expected: typ; actual: typ; why: reason }
  | ExpectedFun of typ
  (* A call passes more arguments than what it calls takes: after takes of
    them, the result is of a type that is no function *)
  | TooManyArguments of
      { callee: string option; takes: int; given: int; typ: typ }
  | ExpectedForall of typ
  | ExpectedData of typ
  | ExpectedCodata of typ
  | XtorArityMismatch of { xtor: sym; expected: int; got: int }
  | TypeArgArityMismatch of { xtor: sym; expected: int; got: int }
  | NonExhaustive of { dec: sym; missing: sym list }
  | UnificationFailed of typ * typ
  (* The two types are equal or not depending on a stuck call *)
  | StuckMatch of { xtor: sym; left: typ; right: typ }
  | EscapingTypeVar of { var: var; typ: typ }
  | EscapingBoundVar of { var: var; typ: typ }
  | RefinedTypeEscapes of { var: var; refined: typ; typ: typ }
  | UnresolvedType of typ
  | KindError of kind_error
  | UsageMismatch of { var: var; declared: use; uses: use }
  | LinearField of { dec: sym; xtor: sym }
  | UsageInstance of { param: var; bound: use; arg: typ; usage: use }
  | LinearConstant of typ
  (* An error at a place of the source *)
  | Located of span * check_error
  (* An error that was found before checking *)
  | Reported of Common.Diagnostic.t

let ( let* ) = Result.bind

(* An error is at the innermost place around it *)
let locate (span: span) (e: check_error) : check_error =
  match e with Located _ | Reported _ -> e | _ -> Located (span, e)

(* What goes wrong in r is at the place of the term, if it has one *)
let at_place (tm: term) (r: ('a, check_error) result)
    : ('a, check_error) result =
  match place tm with
    Some span -> Result.map_error (locate span) r | None -> r

(* ========================================================================= *)
(* Context Helpers                                                           *)
(* ========================================================================= *)

let lookup_var (ctx: tc_context) (v: var) : (chiral_typ, check_error) result =
  match Ident.find_opt v ctx.term_vars with
    Some ut -> Ok ut | None -> Error (UnboundVariable v)

let lookup_var_typ (ctx: tc_context) (v: var) : (typ, check_error) result =
  match Ident.find_opt v ctx.term_vars with
    Some t -> Ok t | None -> Error (UnboundVariable v)

let extend_var (ctx: tc_context) (v: var) (ut: chiral_typ) : tc_context =
  { ctx with term_vars = Ident.add v ut ctx.term_vars }

let extend_vars (ctx: tc_context) (bindings: (var * chiral_typ) list) : tc_context =
  List.fold_left (fun ctx (v, ut) -> extend_var ctx v ut) ctx bindings

let extend_tyvar (ctx: tc_context) (v: var) (k: typ) : tc_context =
  { ctx with tyctx = { ctx.tyctx with typ_vars = Ident.add v k ctx.tyctx.typ_vars } }

let extend_tyvars (ctx: tc_context) (bindings: (var * typ) list) : tc_context =
  List.fold_left (fun ctx (v, k) -> extend_tyvar ctx v k) ctx bindings

let lookup_def (ctx: tc_context) (p: Path.t) : (def_sig, check_error) result =
  match Path.find_opt p ctx.defs with
    Some d -> Ok d | None -> Error (UnboundSymbol p)

let lookup_dec (ctx: tc_context) (p: Path.t) : (dec, check_error) result =
  match Path.find_opt p ctx.tyctx.decs with
    Some d -> Ok d | None -> Error (UnboundDeclaration p)

let find_xtor (dec: dec) (xtor_name: Path.t) : xtor option =
  List.find_opt (fun (x: xtor) -> Path.equal x.name xtor_name) dec.xtors

(* ========================================================================= *)
(* Fresh Variables and Unification                                           *)
(* ========================================================================= *)

(** Create a fresh type metavariable *)
let fresh_meta () : typ = TMeta (Ident.fresh ())

let rec metas_of (t: typ) : Ident.t list =
  match t with
    TMeta m -> [m]
  | _ -> List.concat_map metas_of (parts t)

(** Replace the solved meta-variables of a type, and only those *)
let rec resolve_metas (sbs: subst) (t: typ) : typ =
  let go = resolve_metas sbs in
  match t with
    TMeta m ->
      (match Ident.find_opt m sbs with Some t' -> go t' | None -> t)
  | _ -> map_parts go t

(** Does part occur in t? *)
let rec contains (part: typ) (t: typ) : bool =
  t = part || List.exists (contains part) (parts t)

(** Unify two types, returning updated substitution or error *)
let unify_or_error
    (t1: typ) (t2: typ) (sbs: subst) : (subst, check_error) result =
  match unify t1 t2 sbs with
    Some sbs' -> Ok sbs'
  | None ->
      match escaping t1 t2 sbs with
        Some (var, typ) -> Error (EscapingBoundVar { var; typ })
      | None ->
          let shown t = normal_form (apply_subst sbs t) in
          Error (UnificationFailed (shown t1, shown t2))

(** A term of the actual type is where the expected type is needed *)
let expect ~(why: reason) (expected: typ) (actual: typ) (sbs: subst)
    : (subst, check_error) result =
  match unify_or_error expected actual sbs with
    Error (UnificationFailed (expected, actual)) ->
      Error (TypeMismatch { expected; actual; why })
  | result -> result

(* ========================================================================= *)
(* Type Extraction Helpers                                                   *)
(* ========================================================================= *)

(** Extract function domain and codomain, of a -> or a -o type. A type
  that is not known yet is taken to be a -> type. *)
let expect_fun (sbs: subst) (t: typ)
    : (typ * typ * subst, check_error) result =
  let t' = apply_subst sbs t in
  match as_arrow t', t' with
    Some (_, dom, cod), _ -> Ok (dom, cod, sbs)
  | None, TMeta _ ->
      (* Unify with fresh function type *)
      let a = fresh_meta () in
      let b = fresh_meta () in
      (match unify t' (fun_sgn a b) sbs with
        Some sbs -> Ok (a, b, sbs) | None -> Error (ExpectedFun t'))
  | _ -> Error (ExpectedFun t')

(** Extract forall binder and body, depolarizing the body *)
let expect_forall (sbs: subst) (t: typ)
    : (Ident.t * typ * typ, check_error) result =
  let t' = apply_subst sbs t in
  match t' with
    Forall (x, k, body) -> Ok (x, k, body)
  | _ -> Error (ExpectedForall t')

(** Check that a type is a data type (positive polarity). An abstract type is
    not: nothing is known of its constructors. *)
let expect_data (ctx: tc_context) (sbs: subst) (t: typ)
    : (dec * typ list, check_error) result =
  let t' = apply_subst sbs t in
  match t' with
    Sgn (name, args) ->
      let* dec = lookup_dec ctx name in
      if dec.data_sort = Data && not (is_abstract ctx.tyctx name)
      then Ok (dec, args)
      else Error (ExpectedData t')
  | _ -> Error (ExpectedData t')

(** Check that a type is a codata type (negative polarity) *)
let expect_codata (ctx: tc_context) (sbs: subst) (t: typ)
    : (dec * typ list, check_error) result =
  let t' = apply_subst sbs t in
  match t' with
    Sgn (name, args) ->
      let* dec = lookup_dec ctx name in
      if dec.data_sort = Codata then Ok (dec, args)
      else Error (ExpectedCodata t')
  | _ -> Error (ExpectedCodata t')

(* ========================================================================= *)
(* Usage Checking                                                            *)
(* ========================================================================= *)

(** Usage of the values of a type, with meta-variables resolved by sbs *)
let usage_of (ctx: tc_context) (sbs: subst) (ty: typ) : use =
  usage_in ctx.tyctx (apply_subst sbs ty)

(** How often x is used by tm. Alternative branches must agree, and so must
    the methods of a `new`: only one of them runs on a linear object. *)
let rec count_uses (ctx: tc_context) (sbs: subst) (x: var) (tm: typed_term)
    : use =
  let go = count_uses ctx sbs x in
  let sum = List.fold_left (fun u t -> Use.add u (go t)) Era in
  let under vars body =
    if List.exists (Ident.equal x) vars then Era else go body in
  let clause (_, _, tm_vars, body) = under tm_vars body in
  let alternatives clauses = match List.map clause clauses with
      [] -> Era
    | u :: us -> List.fold_left Use.join u us
  in
  (* What an object captures is used as often as the object itself *)
  let captured ty uses = Use.mul (usage_of ctx sbs ty) uses in
  match tm with
    TypedVar (y, _) -> if Ident.equal x y then Lin else Era
  | TypedLit _ | TypedSym _ | TypedAlloc _ -> Era
  | TypedBinop (_, t, u) | TypedFill (t, u, _) | TypedCompose (t, u, _)
  | TypedPut (t, u, _) ->
      sum [t; u]
  | TypedApp _ ->
      let rec spine t = match t with
          TypedApp (f, arg, _) ->
            let (head, uses, n) = spine f in
            (head, Use.add uses (go arg), n + 1)
        | TypedIns (f, _, _, _) -> spine f
        | _ -> (t, Era, 0)
      in
      let (head, arg_uses, _) = spine tm in
      (* Arguments are evaluated once, also by a partial application: the
        function type it gets says whether it holds a linear value *)
      Use.add (go head) arg_uses
  | TypedIns (t, _, _, _) | TypedFinalize (t, _) | TypedUnop (_, t)
  | TypedTake (t, _) | TypedAbort (t, _) | TypedCast (t, _) -> go t
  | TypedAll (_, t, ty) -> captured ty (go t)
  | TypedLam (y, _, body, ty) -> captured ty (under [y] body)
  | TypedLet (y, rhs, body, _) -> Use.add (go rhs) (under [y] body)
  | TypedMatch (scrut, clauses, _) ->
      Use.add (go scrut) (alternatives clauses)
  | TypedNew (clauses, ty) -> captured ty (alternatives clauses)
  | TypedCtor (_, _, _, args, _) | TypedDtor (_, _, _, args, _)
  | TypedExtern (_, args) -> sum args
  | TypedIf (cond, thn, els, _) ->
      Use.add (go cond) (Use.join (go thn) (go els))
  | TypedUnfold (dvars, d, _, body, _) -> Use.add (go d) (under dvars body)
  | TypedUpdate (t, dvar, u, _) -> Use.add (go t) (under [dvar] u)

(** Each binding must be used as its type says: exactly once if the type is
    linear, never if it is erased. The substitution is the one after
    checking the scope, so that binder types are resolved. *)
let check_usage (ctx: tc_context) (sbs: subst) (scope: typed_term)
    (bindings: (var * typ) list) : (unit, check_error) result =
  List.fold_left (fun acc (x, ty) ->
    let* () = acc in
    let declared = usage_of ctx sbs ty in
    if declared = Unr then Ok ()
    else
      let uses = count_uses ctx sbs x scope in
      if Use.leq declared uses then Ok ()
      else Error (UsageMismatch { var = x; declared; uses })
  ) (Ok ()) bindings

(** A type parameter can only be instantiated with a type whose values may
    be used the way the kind of the parameter says. *)
let check_instance (ctx: tc_context) (sbs: subst)
    ((param, kind): var * typ) (arg: typ) : (unit, check_error) result =
  let bound = kind_usage kind in
  let usage = usage_of ctx sbs arg in
  if Use.leq usage bound then Ok ()
  else Error (UsageInstance { param; bound; arg = apply_subst sbs arg; usage })

let check_instances (ctx: tc_context) (sbs: subst)
    (params: (var * typ) list) (args: typ list) : (unit, check_error) result =
  List.fold_left2 (fun acc param arg ->
    let* () = acc in check_instance ctx sbs param arg
  ) (Ok ()) params args

(** The type arguments of an xtor for its existentials: the last ones *)
let existential_args (xtor: xtor) (type_args: typ list) : typ list =
  List.filteri (fun i _ -> i >= List.length xtor.quantified) type_args

(** What a constructor hides must fit its bound: a match knows no more of
    it. A parameter of the constructed type is free if that type is linear. *)
let check_ctor_instance (ctx: tc_context) (sbs: subst) (xtor: xtor)
    (type_args: typ list) (result: typ) : (unit, check_error) result =
  let* () = check_instances ctx sbs xtor.existentials
    (existential_args xtor type_args) in
  if usage_of ctx sbs result = Lin then Ok ()
  else
    check_instances ctx sbs xtor.quantified
      (List.filteri (fun i _ -> i < List.length xtor.quantified) type_args)

(** A type annotation has to be the type of a value *)
let check_annotation (ctx: tc_context) (ty: typ)
    : (unit, check_error) result =
  Result.map_error (fun e -> KindError e)
    (check_kind ctx.tyctx ty (Base (Types.MelcoreBase.Typ Unr)))

(** The parameter and result types that a definition declares are types.
    One without parameters is code that runs wherever it is mentioned, not
    a value that is there once: it cannot have a linear type. *)
let check_interface (ctx: tc_context) (s: def_sig)
    : (unit, check_error) result =
  let ctx = extend_tyvars ctx s.type_params in
  let* () = List.fold_left (fun acc ty ->
    let* () = acc in check_annotation ctx ty
  ) (Ok ()) (List.map snd s.term_params @ [s.return_type]) in
  if s.term_params = [] && usage_of ctx Ident.emptytbl s.return_type = Lin
  then Error (LinearConstant s.return_type)
  else Ok ()

(** Type arguments are not kind-checked, but what they call must be promoted *)
let check_type_args (tys: typ list) : (unit, check_error) result =
  Result.map_error (fun e -> KindError e) (check_all check_calls tys)

(** An unrestricted or erased data type may not have a field of linear type.
    A type parameter of a constructor is linear if its kind says so. *)
let check_declaration (ctx: tc_context) (dec: dec)
    : (unit, check_error) result =
  let linear (x: xtor) ct =
    usage_of (extend_tyvars ctx (x.quantified @ x.existentials))
      Ident.emptytbl (strip_chirality ct) = Lin in
  if dec.data_sort = Codata || dec.usage = Lin then Ok ()
  else
    match List.find_opt (fun (x: xtor) ->
      List.exists (linear x) x.argument_types) dec.xtors
    with
      Some x -> Error (LinearField { dec = dec.name; xtor = x.name })
    | None -> Ok ()

(* ========================================================================= *)
(* Xtor Instantiation                                                        *)
(* ========================================================================= *)

(** Instantiate an xtor for destructor calls, where type_args includes
    both quantified and existential type arguments.
    Returns (inst_args, inst_main) with all type params substituted. *)
let instantiate_dtor (xtor: xtor) (type_args: typ list)
    : typ list * typ =
  let n_quant = List.length xtor.quantified in
  let n_exist = List.length xtor.existentials in
  if List.length type_args <> n_quant + n_exist then
    failwith (Printf.sprintf "instantiate_dtor: expected %d type args, got %d"
      (n_quant + n_exist) (List.length type_args))
  else
    let quant_args = List.filteri (fun i _ -> i < n_quant) type_args in
    let exist_args = List.filteri (fun i _ -> i >= n_quant) type_args in
    let quant_subst = 
      List.fold_left2 (fun s (v, _) arg -> Ident.add v arg s)
        Ident.emptytbl xtor.quantified quant_args
    in
    let exist_subst =
      List.fold_left2 (fun s (v, _) arg -> Ident.add v arg s)
        quant_subst xtor.existentials exist_args
    in
    let inst_args =
      List.map (apply_fresh_subst exist_subst) xtor.argument_types in
    let inst_main = apply_fresh_subst exist_subst xtor.main in
    (inst_args, inst_main)

(** Instantiate an xtor for constructor calls, where type_args includes
    both quantified and existential type arguments.
    Returns (inst_args, inst_main) with all type params substituted. *)
let instantiate_ctor (xtor: xtor) (type_args: typ list)
    : typ list * typ =
  let n_quant = List.length xtor.quantified in
  let n_exist = List.length xtor.existentials in
  if List.length type_args <> n_quant + n_exist then
    failwith (Printf.sprintf "instantiate_ctor: expected %d type args, got %d"
      (n_quant + n_exist) (List.length type_args))
  else
    let quant_args = List.filteri (fun i _ -> i < n_quant) type_args in
    let exist_args = List.filteri (fun i _ -> i >= n_quant) type_args in
    let quant_subst = 
      List.fold_left2 (fun s (v, _) arg -> Ident.add v arg s)
        Ident.emptytbl xtor.quantified quant_args
    in
    let exist_subst =
      List.fold_left2 (fun s (v, _) arg -> Ident.add v arg s)
        quant_subst xtor.existentials exist_args
    in
    let inst_args =
      List.map (apply_fresh_subst exist_subst) xtor.argument_types in
    let inst_main = apply_fresh_subst exist_subst xtor.main in
    (inst_args, inst_main)

(** Make the type parameters of a pattern rigid. params are the metas that
    stand for the parameters of its xtor; ty_vars are the pattern's variables.
    A parameter the matched type leaves open becomes a rigid variable (the
    pattern's, or a fresh one if that is a wildcard or already bound). For a
    determined one, the pattern's variable is another name for its type.
    Returns context, substitution, pattern variables, rigid ones, names. *)
let bind_pattern_tyvars (ctx: tc_context) (sbs: subst)
    (params: (Ident.t * typ) list) (ty_vars: var list)
    : (tc_context * subst * var list * var list * var list, check_error) result =
  let is_param m = List.exists (fun (p, _) -> Ident.equal p m) params in
  let pattern_vars =
    if ty_vars = [] then List.map (fun _ -> None) params
    else List.map Option.some ty_vars in
  let* (ctx, sbs, vars, rigid, names) =
    List.fold_left2 (fun acc (meta, kind) pattern_var ->
      let* (ctx, sbs, vars, rigid, names) = acc in
      let taken v =
        Ident.name v = "_" || Ident.contains_key v ctx.tyctx.typ_vars in
      match apply_subst sbs (TMeta meta), pattern_var with
        TMeta m, _ when is_param m ->
          let v = match pattern_var with
              Some v when not (taken v) -> v
            | _ -> Ident.mk (Ident.name m) in
          Ok (extend_tyvar ctx v kind, Ident.add m (TVar v) sbs,
              v :: vars, v :: rigid, names)
      (* Not written and determined: a variable that nothing mentions *)
      | _, None ->
          Ok (ctx, sbs, Ident.mk (Ident.name meta) :: vars, rigid, names)
      | ty, Some v when taken v ->
          let* sbs =
            if Ident.name v = "_" then Ok sbs
            else unify_or_error (TVar v) ty sbs in
          Ok (extend_tyvar ctx v kind, sbs, v :: vars, rigid, names)
      | ty, Some v ->
          let sbs = if occurs v ty then sbs else Ident.add v ty sbs in
          Ok (extend_tyvar ctx v kind, sbs, v :: vars, rigid, v :: names)
    ) (Ok (ctx, sbs, [], [], [])) params pattern_vars
  in
  Ok (ctx, sbs, List.rev vars, rigid, names)

(** The names a pattern gave to types are replaced by those types *)
let resolve_names (sbs: subst) (names: var list) (tm: typed_term)
    : typed_term =
  if names = [] then tm
  else
    subst_type_in_typed_term (List.fold_left (fun s v ->
      Ident.add v (apply_subst sbs (TVar v)) s) Ident.emptytbl names) tm

(* ========================================================================= *)
(* Bidirectional Type Inference                                              *)
(* ========================================================================= *)

(** The type arguments of an xtor: those not written are to be found *)
let complete_type_args (xtor: xtor) (type_args: typ list) : typ list =
  let missing = List.length xtor.quantified + List.length xtor.existentials
    - List.length type_args in
  type_args @ List.init (max 0 missing) (fun _ -> fresh_meta ())

(** How a term of a ∀ type is put at type arguments that are to be found,
    and its type then *)
let rec instantiation (sbs: subst) (ty: typ)
    : (typed_term -> typed_term) * typ =
  match apply_subst sbs ty with
    Forall (x, k, body) ->
      let arg = fresh_meta () in
      let result = apply_fresh_subst (Ident.add x arg Ident.emptytbl) body in
      let (rest, ty) = instantiation sbs result in
      ((fun tm -> rest (TypedIns (tm, arg, k, result))), ty)
  | _ -> (Fun.id, ty)

let instantiate (sbs: subst) (tm: typed_term) (ty: typ) : typed_term * typ =
  let (at, ty) = instantiation sbs ty in
  (at tm, ty)

(** What a call calls, if it has a name *)
let rec callee_name (tm: term) : string option =
  match bare tm with
    Sym p -> Some (Path.name p)
  | Var x -> Some (Ident.name x)
  | Ins (t, _) -> callee_name t
  | _ -> None

(** Infer the type of a term, returning (typed_term, type, substitution) *)
let rec infer (ctx: tc_context) (sbs: subst) (tm: term)
    : (typed_term * typ * subst, check_error) result =
  match tm with
    Lit v -> Ok (TypedLit v, Ext (type_of v), sbs)

  | At (span, t) -> Result.map_error (locate span) (infer ctx sbs t)

  | Invalid report -> Error (Reported report)

  | Binop (op, t, u) ->
      let why = Operand (binop_to_string op) in
      (match float_operator op with
        None ->
          let (left, right, result) = binop_type op in
          let* (t', _, sbs) = check ~why ctx sbs t (Ext left) in
          let* (u', _, sbs) = check ~why ctx sbs u (Ext right) in
          Ok (TypedBinop (op, t', u'), Ext result, sbs)
      (* The operator on floats if one of the operands is a float *)
      | Some float_op ->
          let* (t', t_ty, sbs) = infer ctx sbs t in
          let* (u', u_ty, sbs) = infer ctx sbs u in
          let is_float ty =
            match apply_subst sbs ty with Ext Float -> true | _ -> false in
          let op = if is_float t_ty || is_float u_ty then float_op else op in
          let (left, right, result) = binop_type op in
          let* sbs = at_place t (expect ~why (Ext left) t_ty sbs) in
          let* sbs = at_place u (expect ~why (Ext right) u_ty sbs) in
          Ok (TypedBinop (op, t', u'), Ext result, sbs))

  | Unop (op, t) ->
      let (operand, result) = unop_type op in
      let* (t', _, sbs) =
        check ~why:(Operand (unop_to_string op)) ctx sbs t (Ext operand) in
      Ok (TypedUnop (op, t'), Ext result, sbs)

  (* An argument is a float or else an int *)
  | Extern (f, args) ->
      let rec words sbs i = function
          [] -> Ok ([], sbs)
        | t :: rest ->
            let* (t', ty, sbs) = infer ctx sbs t in
            let* sbs = match apply_subst sbs ty with
                Ext Float -> Ok sbs
              | _ ->
                  at_place t (expect ~why:(Argument (Some f.symbol, i))
                    (Ext Int) ty sbs) in
            let* (rest', sbs) = words sbs (i + 1) rest in
            Ok (t' :: rest', sbs)
      in
      let* (args', sbs) = words sbs 1 args in
      Ok (TypedExtern (f, args'), Ext f.result, sbs)

  | If (cond, then_branch, else_branch) ->
      let* (cond', _, sbs) = check ~why:Condition ctx sbs cond (Ext Bool) in
      let* (then', then_ty, sbs) = infer ctx sbs then_branch in
      let* (else', _, sbs) =
        check ~why:Branches ctx sbs else_branch then_ty in
      Ok (TypedIf (cond', then', else', then_ty), then_ty, sbs)

  | Var x ->
      let* ty = lookup_var_typ ctx x in
      Ok (TypedVar (x, ty), ty, sbs)

  | Sym p ->
      let* (def: def_sig) = lookup_def ctx p in
      (* Linear is what its own type parameters say *)
      let def_ctx = extend_tyvars ctx def.type_params in
      let ty = reference_type (usage_of def_ctx sbs) def in
      Ok (TypedSym (p, ty), ty, sbs)

  | App _ ->
      let rec spine tm args = match tm with
          App (f, arg) -> spine f (arg :: args)
        | _ -> (tm, args) in
      let (head, args) = spine tm [] in
      let* (head', head_ty, sbs) = infer ctx sbs head in
      let callee = callee_name head in
      let given = List.length args in
      (* A group is a run of arguments whose expected types the function
        type gives: they are checked together, see check_args. first is
        which argument of the call it starts with. *)
      let apply (f', sbs) first group =
        let* (args', sbs) = check_args ctx sbs
          ~why:(fun i -> Argument (callee, first + i))
          (List.map (fun (_, _, dom, _) -> dom) group)
          (List.map (fun (_, arg, _, _) -> arg) group) in
        Ok (List.fold_left2 (fun f' (at, _, _, cod) arg' ->
          TypedApp (at f', arg', cod)) f' group args', sbs) in
      let rec go f' f_ty sbs first group = function
          [] ->
            let* (f', sbs) = apply (f', sbs) first (List.rev group) in
            Ok (f', f_ty, sbs)
        | arg :: rest as args ->
            let (at, ty) = instantiation sbs f_ty in
            (match as_arrow (apply_subst sbs ty) with
              Some (_, dom, cod) ->
                go f' cod sbs first ((at, arg, dom, cod) :: group) rest
            (* The arguments so far may tell what the function is *)
            | None when group <> [] ->
                let* (f', sbs) = apply (f', sbs) first (List.rev group) in
                go f' f_ty sbs (first + List.length group) [] args
            | None ->
                let* (dom, cod, sbs) = Result.map_error (function
                    ExpectedFun typ ->
                      TooManyArguments { callee; takes = first - 1; given; typ }
                  | e -> e) (expect_fun sbs ty) in
                go f' cod sbs first [(at, arg, dom, cod)] rest)
      in
      go head' head_ty sbs 1 [] args

  | Ins (t, ty_arg) ->
      let* (t', t_ty, sbs) = infer ctx sbs t in
      let* (x, k, body) = expect_forall sbs t_ty in
      (* Kind check the type argument *)
      let* () =
        match check_kind ctx.tyctx ty_arg k with
          Ok () -> Ok ()
        | Error e -> Error (KindError e)
      in
      let* () = check_instance ctx sbs (x, k) ty_arg in
      let result_ty =
        apply_fresh_subst (Ident.add x ty_arg Ident.emptytbl) body
      in
      Ok (TypedIns (t', ty_arg, k, result_ty), result_ty, sbs)

  | Lam (u, x, ann, body) ->
      let* arg_ty = match ann with
          Some t -> let* () = check_annotation ctx t in Ok t
        | None -> Ok (fresh_meta ()) in
      let ctx' = extend_var ctx x (prd arg_ty) in
      let* (body', body_ty, sbs) = infer ctx' sbs body in
      let* () = check_usage ctx sbs body' [(x, arg_ty)] in
      let fun_ty = arrow_sgn u arg_ty body_ty in
      Ok (TypedLam (x, arg_ty, body', fun_ty), fun_ty, sbs)

  | All ((x, k), body) ->
      let ctx' = extend_tyvar ctx x k in
      let* (body', body_ty, sbs) = infer ctx' sbs body in
      let all_ty = Forall (x, k, body_ty) in
      Ok (TypedAll ((x, k), body', all_ty), all_ty, sbs)

  | Let (x, ann, rhs, body) ->
      let* (rhs', rhs_ty, sbs) = infer_bound ctx sbs ann rhs in
      let ctx' = extend_var ctx x (prd rhs_ty) in
      let* (body', body_ty, sbs) = infer ctx' sbs body in
      let* () = check_usage ctx sbs body' [(x, rhs_ty)] in
      Ok (TypedLet (x, rhs', body', body_ty), body_ty, sbs)

  | Match (scrut, branches) ->
      let* (scrut', scrut_ty, sbs) = infer ctx sbs scrut in
      let (scrut', scrut_ty) = instantiate sbs scrut' scrut_ty in
      let* (dec, type_args) = expect_data ctx sbs scrut_ty in
      let result_ty = fresh_meta () in
      let* (typed_branches, sbs) =
        infer_match_branches ~why:Branches ctx sbs dec type_args branches
          result_ty
      in
      (* GADT-aware exhaustiveness check using common/types.ml *)
      let covered = List.map (fun (xtor_name, _, _, _) -> xtor_name) branches in
      let tyctx = { ctx.tyctx with subst = sbs } in
      let missing = check_exhaustive tyctx dec type_args covered in
      let* () =
        if missing = [] then Ok ()
        else Error (NonExhaustive { dec = dec.name; missing })
      in
      Ok (TypedMatch (scrut', typed_branches, result_ty), result_ty, sbs)

  | New (ann, branches) ->
      let* result_ty = match ann with
          Some t -> let* () = check_annotation ctx t in Ok t
        | None -> Ok (fresh_meta ()) in
      let* (dec, type_args) = expect_codata ctx sbs result_ty in
      let* (typed_branches, sbs) =
        infer_new_branches ctx sbs dec type_args branches
      in
      (* GADT-aware exhaustiveness check using common/types.ml *)
      let covered = List.map (fun (xtor_name, _, _, _) -> xtor_name) branches in
      let tyctx = { ctx.tyctx with subst = sbs } in
      let missing = check_exhaustive tyctx dec type_args covered in
      let* () =
        if missing = [] then Ok ()
        else Error (NonExhaustive { dec = dec.name; missing })
      in
      Ok (TypedNew (typed_branches, result_ty), result_ty, sbs)

  | Ctor (dec_name, xtor_name, type_args, term_args) ->
      let* dec = lookup_dec ctx dec_name in
      (match find_xtor dec xtor_name with
        None -> Error (UnboundXtor (dec_name, xtor_name))
      | Some xtor ->
          (* For constructor calls, type_args includes both quantified AND existential args *)
          let type_args = complete_type_args xtor type_args in
          let expected_ty_args = List.length xtor.quantified + List.length xtor.existentials in
          if List.length type_args <> expected_ty_args then
            Error (TypeArgArityMismatch
              { xtor = xtor_name
              ; expected = expected_ty_args
              ; got = List.length type_args })
          else if List.length term_args <> List.length xtor.argument_types then
            Error (XtorArityMismatch
              { xtor = xtor_name
              ; expected = List.length xtor.argument_types
              ; got = List.length term_args })
          else
            let inst_args, inst_main = instantiate_ctor xtor type_args in
            let* () = check_type_args type_args in
            let* () = check_ctor_instance ctx sbs xtor type_args inst_main in
            let* (typed_args, sbs) = check_args ctx sbs
              ~why:(fun i -> Argument (Some (Path.basename xtor_name), i + 1))
              inst_args term_args in
            Ok (TypedCtor (dec_name, xtor_name, type_args, typed_args, inst_main), inst_main, sbs))

  | Dtor (dec_name, xtor_name, type_args, term_args) ->
      let* dec = lookup_dec ctx dec_name in
      (match find_xtor dec xtor_name with
        None -> Error (UnboundXtor (dec_name, xtor_name))
      | Some xtor ->
          (* For destructor calls, type_args includes both quantified AND existential args *)
          let type_args = complete_type_args xtor type_args in
          let expected_ty_args = List.length xtor.quantified + List.length xtor.existentials in
          if List.length type_args <> expected_ty_args then
            Error (TypeArgArityMismatch
              { xtor = xtor_name
              ; expected = expected_ty_args
              ; got = List.length type_args })
          else
            (* For destructors:
              Surface: dtor: {qi's}{ei's} main -> argN -> ... -> arg0
              Domain:  argument_types = [arg0; ...; argN], main = "this" type
              AST:     Dtor(_, _, [qi's; ei's], [this; tN; ...; t1]) : arg0
               
              So term_args = [this; tN; ...; t1]
              Expected types = [main; argN; ...; arg1] = main :: (reverse (tail argument_types))
              Result type = arg0 = head of argument_types *)
            let inst_args, inst_main = instantiate_dtor xtor type_args in
            let* () = check_type_args type_args in
            (* A method is checked with its own type parameters as bound *)
            let* () = check_instances ctx sbs xtor.existentials
              (existential_args xtor type_args) in
            let (result_ty, regular_args) = match inst_args with
                [] -> (inst_main, [])  (* No arguments - result is main *)
              | arg0 :: rest -> (arg0, List.rev rest)
            in
            let expected_term_types = prd inst_main :: List.map prd regular_args in
            if List.length term_args <> List.length expected_term_types then
              Error (XtorArityMismatch
                { xtor = xtor_name
                ; expected = List.length expected_term_types
                ; got = List.length term_args })
            else
              let* (typed_args, sbs) = check_args ctx sbs
                ~why:(fun i ->
                  Argument (Some (Path.basename xtor_name), i + 1))
                expected_term_types term_args in
              Ok (TypedDtor (dec_name, xtor_name, type_args, typed_args, result_ty), result_ty, sbs))

  (* ===== Destination Primitives ===== *)
  
  (* alloc{a}() : [1] lack(a)(dest(a)) *)
  | Alloc a ->
      let* () = check_type_args [a] in
      let result_ty = lack_sgn a (Dest a) in
      Ok (TypedAlloc (a, result_ty), result_ty, sbs)

  (* fill(d)(t) : unit   where d:[1] dest(a), t:[ω] a *)
  | Fill (d, t) ->
      (* Infer type of d, expect dest(a) *)
      let a = fresh_meta () in
      let dest_ty = Dest a in
      let* (d', _, sbs) = check ~why:(Operand "fill") ctx sbs d dest_ty in
      (* Check t against the inner type a *)
      let* (t', _, sbs) = check ~why:(Operand "fill") ctx sbs t a in
      let result_ty = unit_sgn in
      Ok (TypedFill (d', t', result_ty), result_ty, sbs)

  (* Unsafe.take{a}(p) : a   where p: int. Nothing says that a is the type
    of what was put there. *)
  | Take (ann, p) ->
      let* a = match ann with
          Some a -> let* () = check_type_args [a] in Ok a
        | None -> Ok (fresh_meta ()) in
      let* (p', _, sbs) =
        check ~why:(Operand "Unsafe.take") ctx sbs p (Ext Int) in
      Ok (TypedTake (p', a), a, sbs)

  (* Unsafe.put(p)(t) : unit   where p: int, t: a *)
  | Put (p, t) ->
      let* (p', _, sbs) =
        check ~why:(Operand "Unsafe.put") ctx sbs p (Ext Int) in
      let* (t', _, sbs) = infer ctx sbs t in
      let result_ty = unit_sgn in
      Ok (TypedPut (p', t', result_ty), result_ty, sbs)

  (* Unsafe.abort{a}(t) : a   where t: int *)
  | Abort (ann, t) ->
      let* a = match ann with
          Some a -> let* () = check_type_args [a] in Ok a
        | None -> Ok (fresh_meta ()) in
      let* (t', _, sbs) =
        check ~why:(Operand "Unsafe.abort") ctx sbs t (Ext Int) in
      Ok (TypedAbort (t', a), a, sbs)

  (* Unsafe.cast{a}(t) : a   where t is of any type: that it is the type a
    without sealing is known only when the modules are linked *)
  | Cast (ann, t) ->
      let* a = match ann with
          Some a -> let* () = check_type_args [a] in Ok a
        | None -> Ok (fresh_meta ()) in
      let* (t', _, sbs) = infer ctx sbs t in
      Ok (TypedCast (t', a), a, sbs)

  (* let (dj) = d @ ctor{ai} in body : c 
    where d:[1] dest(c), ctor{ai}(bj): c, and dj:[1] dest(bj) *)
  | Unfold (dvars, d, ctor, body) ->
      let* (d', bindings, ctor, sbs) = infer_unfold ctx sbs dvars d ctor in
      let ctx' = extend_vars ctx (List.map (fun (v, ty) -> (v, prd ty)) bindings) in
      let* (body', body_ty, sbs) = infer ctx' sbs body in
      let* () = check_usage ctx sbs body' bindings in
      Ok (TypedUnfold (dvars, d', ctor, body', body_ty), body_ty, sbs)

  (* update t with { (d) => u } : [1] lack(a)(c)
    where t:[1] lack(a)(b), d:[1] b, u:[1] c *)
  | Update (t, dvar, u) ->
      (* t has type lack(a)(b) for some a, b *)
      let a = fresh_meta () in
      let b = fresh_meta () in
      let t_expected = lack_sgn a b in
      let* (t', _, sbs) = check ~why:(Operand "update") ctx sbs t t_expected in
      (* Apply substitution to get the resolved types *)
      let a' = apply_subst sbs a in
      let b' = apply_subst sbs b in
      (* dvar has type b' *)
      let ctx' = extend_var ctx dvar (prd b') in
      let* (u', u_ty, sbs) = infer ctx' sbs u in
      let* () = check_usage ctx sbs u' [(dvar, b')] in
      let result_ty = lack_sgn a' u_ty in
      Ok (TypedUpdate (t', dvar, u', result_ty), result_ty, sbs)

  (* compose(t)(u) : lack(a)(c) where t: lack(a)(dest(b)), u: lack(b)(c) *)
  | Compose (t, u) ->
      let a = fresh_meta () in
      let b = fresh_meta () in
      let c = fresh_meta () in
      let t_expected = lack_sgn a (Dest b) in
      let u_expected = lack_sgn b c in
      let why = Operand "compose" in
      let* (t', _, sbs) = check ~why ctx sbs t t_expected in
      let* (u', _, sbs) = check ~why ctx sbs u u_expected in
      let a' = apply_subst sbs a in
      let c' = apply_subst sbs c in
      let result_ty = lack_sgn a' c' in
      Ok (TypedCompose (t', u', result_ty), result_ty, sbs)

  (* finalize(t) : a  where t:[1] lack(a)(unit) *)
  | Finalize t ->
      let a = fresh_meta () in
      let t_expected = lack_sgn a unit_sgn in
      let* (t', _, sbs) =
        check ~why:(Operand "finalize") ctx sbs t t_expected in
      let result_type = apply_subst sbs a in
      Ok (TypedFinalize (t', result_type), result_type, sbs)

(** The bound term of a let, checked against its annotation if it has one *)
and infer_bound (ctx: tc_context) (sbs: subst) (ann: typ option) (rhs: term)
    : (typed_term * typ * subst, check_error) result =
  match ann with
    None -> infer ctx sbs rhs
  | Some ty ->
      let* () = check_annotation ctx ty in
      check ~why:Annotated ctx sbs rhs ty

(** The destination of an unfold, the destinations it binds, and the
    constructor with all its type arguments *)
and infer_unfold (ctx: tc_context) (sbs: subst) (dvars: var list) (d: term)
    ((dec_name, xtor_name, type_args): sym * sym * typ list)
    : (typed_term * (var * typ) list * (sym * sym * typ list) * subst,
       check_error) result =
  let* dec = lookup_dec ctx dec_name in
  match find_xtor dec xtor_name with
    None -> Error (UnboundXtor (dec_name, xtor_name))
  | Some xtor ->
      let type_args = complete_type_args xtor type_args in
      let inst_args, inst_main = instantiate_ctor xtor type_args in
      let* () = check_type_args type_args in
      let* () = check_ctor_instance ctx sbs xtor type_args inst_main in
      let* (d', _, sbs) =
        check ~why:(Operand "@") ctx sbs d (Dest inst_main) in
      if List.length dvars <> List.length inst_args then
        Error (XtorArityMismatch
          { xtor = xtor_name
          ; expected = List.length inst_args
          ; got = List.length dvars })
      else
        Ok (d', List.map2 (fun v ty -> (v, Dest ty)) dvars inst_args,
            (dec_name, xtor_name, type_args), sbs)

(** Check a term against an expected type, which it has for the reason why *)
and check ~(why: reason) (ctx: tc_context) (sbs: subst) (tm: term)
    (expected: typ) : (typed_term * typ * subst, check_error) result =
  match tm with
    At (span, t) ->
      Result.map_error (locate span) (check ~why ctx sbs t expected)

  | Lam (u, x, None, body) ->
      (* Check lambda against the function type of its own kind *)
      let* (dom, cod, sbs) = match as_arrow (apply_subst sbs expected) with
          Some (u', dom, cod) when u' = u -> Ok (dom, cod, sbs)
        | Some (_, dom, cod) ->
            (* No conversion between -> and -o *)
            Error (TypeMismatch
              { expected = apply_subst sbs expected
              ; actual = arrow_sgn u dom cod; why })
        | None ->
            let dom = fresh_meta () in
            let cod = fresh_meta () in
            (match unify expected (arrow_sgn u dom cod) sbs with
              Some sbs -> Ok (dom, cod, sbs)
            | None -> Error (ExpectedFun (apply_subst sbs expected)))
      in
      let ctx' = extend_var ctx x (prd dom) in
      let* (body', _, sbs) = check ~why ctx' sbs body cod in
      let* () = check_usage ctx sbs body' [(x, dom)] in
      let fun_ty = arrow_sgn u dom cod in
      Ok (TypedLam (x, dom, body', fun_ty), fun_ty, sbs)

  (* The expected type is the one of the body *)
  | Let (x, ann, rhs, body) ->
      let* (rhs', rhs_ty, sbs) = infer_bound ctx sbs ann rhs in
      let ctx' = extend_var ctx x (prd rhs_ty) in
      let* (body', _, sbs) = check ~why ctx' sbs body expected in
      let* () = check_usage ctx sbs body' [(x, rhs_ty)] in
      Ok (TypedLet (x, rhs', body', expected), expected, sbs)

  | If (cond, then_branch, else_branch) ->
      let* (cond', _, sbs) = check ~why:Condition ctx sbs cond (Ext Bool) in
      let* (then', _, sbs) = check ~why ctx sbs then_branch expected in
      let* (else', _, sbs) = check ~why ctx sbs else_branch expected in
      Ok (TypedIf (cond', then', else', expected), expected, sbs)

  | Unfold (dvars, d, ctor, body) ->
      let* (d', bindings, ctor, sbs) = infer_unfold ctx sbs dvars d ctor in
      let ctx' = extend_vars ctx (List.map (fun (v, ty) -> (v, prd ty)) bindings) in
      let* (body', _, sbs) = check ~why ctx' sbs body expected in
      let* () = check_usage ctx sbs body' bindings in
      Ok (TypedUnfold (dvars, d', ctor, body', expected), expected, sbs)

  | Match (scrut, branches) ->
      let* (scrut', scrut_ty, sbs) = infer ctx sbs scrut in
      let (scrut', scrut_ty) = instantiate sbs scrut' scrut_ty in
      let* (dec, type_args) = expect_data ctx sbs scrut_ty in
      let* (typed_branches, sbs) =
        infer_match_branches ~why ctx sbs dec type_args branches expected
      in
      (* GADT-aware exhaustiveness check using common/types.ml *)
      let covered = List.map (fun (xtor_name, _, _, _) -> xtor_name) branches in
      let tyctx = { ctx.tyctx with subst = sbs } in
      let missing = check_exhaustive tyctx dec type_args covered in
      let* () =
        if missing = [] then Ok ()
        else Error (NonExhaustive { dec = dec.name; missing })
      in
      Ok (TypedMatch (scrut', typed_branches, expected), expected, sbs)

  | New (None, branches) ->
      let* (dec, type_args) = expect_codata ctx sbs expected in
      let* (typed_branches, sbs) =
        infer_new_branches ctx sbs dec type_args branches
      in
      (* GADT-aware exhaustiveness check using common/types.ml *)
      let covered = List.map (fun (xtor_name, _, _, _) -> xtor_name) branches in
      let tyctx = { ctx.tyctx with subst = sbs } in
      let missing = check_exhaustive tyctx dec type_args covered in
      let* () =
        if missing = [] then Ok ()
        else Error (NonExhaustive { dec = dec.name; missing })
      in
      Ok (TypedNew (typed_branches, expected), expected, sbs)

  | _ ->
      (* Fall back to inference and unification. Unless a ∀ type is
        expected, one that is found is instantiated. *)
      let* (tm', actual, sbs) = infer ctx sbs tm in
      let (tm', actual) = match apply_subst sbs expected with
          Forall _ -> (tm', actual)
        | _ -> instantiate sbs tm' actual in
      let* sbs = expect ~why expected actual sbs in
      Ok (tm', expected, sbs)

(** Check arguments against expected types; why says what each one is, by
    its position from 0. Functions without annotation are checked last: the
    other arguments may tell what they are applied to. *)
and check_args ~(why: int -> reason) (ctx: tc_context) (sbs: subst)
    (expected: typ list) (args: term list)
    : (typed_term list * subst, check_error) result =
  if List.length expected <> List.length args then
    failwith "check_args: arity mismatch"
  else
    let steps = List.mapi (fun i (arg, exp) -> (i, arg, exp))
      (List.combine args expected) in
    let (functions, others) = List.partition (fun (_, arg, _) ->
      match bare arg with Lam (_, _, None, _) -> true | _ -> false) steps in
    let* (typed, sbs) = List.fold_left (fun acc (i, arg, exp) ->
      let* (typed, sbs) = acc in
      let* (arg', _, sbs) = check ~why:(why i) ctx sbs arg exp in
      Ok ((i, arg') :: typed, sbs)
    ) (Ok ([], sbs)) (others @ functions) in
    Ok (List.map (fun (i, _, _) -> List.assoc i typed) steps, sbs)

(** Type check match branches (data elimination). What is wrong with a
    branch itself is at its pattern. *)
and infer_match_branches ~(why: reason) (ctx: tc_context) (sbs: subst)
    (dec: dec) (type_args: typ list) (branches: branch list) (result_ty: typ)
    : (typed_clause list * subst, check_error) result =
  let rec go sbs acc = function
      [] -> Ok (List.rev acc, sbs)
    | ((_, _, _, body) as branch) :: rest ->
        let* (clause, sbs) = at_place body (one sbs branch) in
        go sbs (clause :: acc) rest
  and one sbs (xtor_name, ty_vars, tm_vars, body) =
        (match find_xtor dec xtor_name with
          None -> Error (UnboundXtor (dec.name, xtor_name))
        | Some xtor ->
            (* Check arity: ty_vars bind ALL type params (quantified +
              existential), or none is written *)
            let expected_ty_vars = List.length xtor.quantified + List.length xtor.existentials in
            if ty_vars <> [] && List.length ty_vars <> expected_ty_vars then
              Error (TypeArgArityMismatch
                { xtor = xtor_name
                ; expected = expected_ty_vars
                ; got = List.length ty_vars })
            else if List.length tm_vars <> List.length xtor.argument_types then
              Error (XtorArityMismatch
                { xtor = xtor_name
                ; expected = List.length xtor.argument_types
                ; got = List.length tm_vars })
            else
              (* The unknowns a branch could solve for the code around it *)
              let outer_metas = List.concat_map (fun ty ->
                metas_of (apply_subst sbs ty)
              ) (result_ty :: type_args @
                 List.map snd (Ident.to_list ctx.term_vars))
              in
              (* For GADT refinement: convert rigid type variables in scrutinee type to
                fresh metas, so they can be unified with constructor result types.
                This enables patterns like nil: vec(a)(zero) to refine k to zero when
                matching against vec(a)(k). Fresh metas are created per-branch. *)
              let (fresh_metas, meta_type_args) =
                List.fold_right (fun ty (metas, args) ->
                  match apply_subst sbs ty with
                    TVar v ->
                      let m = Ident.mk (Ident.name v) in
                      ((v, m) :: metas, TMeta m :: args)
                  | other -> (metas, other :: args)
                ) type_args ([], [])
              in

              (* The type parameters of the xtor start out as metas *)
              let (params, param_sbs) =
                freshen_meta (xtor.quantified @ xtor.existentials) in
              let inst_args = List.map
                (chiral_map (apply_fresh_subst param_sbs)) xtor.argument_types in
              let inst_main = apply_fresh_subst param_sbs xtor.main in

              (* Unify the xtor's main type with the scrutinee type (using metas).
                For GADT: nil's main is vec(?a)(zero), unified with vec(?a')(?k')
                produces ?k' = zero, enabling type refinement.
                Whether the xtor applies must not hinge on a stuck call. *)
              let scrut_ty = Sgn (dec.name, meta_type_args) in
              let stuck = ref None in
              let undecided left right =
                if !stuck = None then stuck := Some (left, right);
                true in
              let* branch_sbs =
                match unify_with undecided inst_main scrut_ty sbs, !stuck with
                  Some branch_sbs, None -> Ok branch_sbs
                | Some _, Some (left, right) ->
                    Error (StuckMatch { xtor = xtor_name; left; right })
                | None, _ -> unify_or_error inst_main scrut_ty sbs
              in

              (* A variable the pattern says nothing about stays rigid; one
                it refines stands for its meta in this branch only. *)
              let* (branch_sbs, refined) = List.fold_left (fun acc (orig, meta) ->
                let* (s, refined) = acc in
                match apply_subst s (TMeta meta) with
                  TMeta m -> Ok (Ident.add m (TVar orig) s, refined)
                | TVar v when Ident.equal v orig -> Ok (s, refined)
                | ty when occurs ~calls:false orig ty ->
                    Error (UnificationFailed (TVar orig, ty))
                | ty when occurs orig ty ->
                    Error (StuckMatch
                      { xtor = xtor_name; left = TVar orig; right = ty })
                | _ -> Ok (Ident.add orig (TMeta meta) s, (orig, meta) :: refined)
              ) (Ok (branch_sbs, [])) fresh_metas in

              let* (ctx', branch_sbs, ty_vars, rigid, names) =
                bind_pattern_tyvars ctx branch_sbs params ty_vars in
              let inst_args' = List.map (chiral_map (apply_subst branch_sbs)) inst_args in
              
              (* Convert refinable TVars in result_ty to their corresponding metas *)
              let tvar_to_meta = List.fold_left (fun s (orig_var, meta_var) ->
                Ident.add orig_var (TMeta meta_var) s
              ) Ident.emptytbl fresh_metas in
              let refined_result_ty = apply_fresh_subst tvar_to_meta result_ty in
              
              let ctx' = extend_vars ctx'
                (List.combine tm_vars inst_args')
              in
              let* (body', _, branch_sbs) =
                check ~why ctx' branch_sbs body refined_result_ty in
              let* () = check_usage ctx' branch_sbs body'
                (List.combine tm_vars inst_args') in
              (* After type-checking, convert local GADT metas back to their original TVars.
                This ensures the typed term doesn't leak branch-local metavariables. *)
              let meta_to_tvar = List.fold_left (fun s (orig_var, meta_var) ->
                Ident.add meta_var (TVar orig_var) s
              ) Ident.emptytbl fresh_metas in
              let body' = subst_type_in_typed_term meta_to_tvar
                (resolve_names branch_sbs names body') in
              let clause = (xtor_name, ty_vars, tm_vars, body') in

              (* What the branch found out about the code around it must
                make sense there: no variable of the pattern, and nothing
                that only holds because of the refinement. *)
              let* () = List.fold_left (fun acc m ->
                let* () = acc in
                match apply_subst branch_sbs (TMeta m) with
                  TMeta m' when Ident.equal m m' -> Ok ()
                | ty ->
                    let image (_, meta) = apply_subst branch_sbs (TMeta meta) in
                    match List.find_opt (fun v -> occurs v ty) rigid,
                          List.find_opt (fun r -> contains (image r) ty) refined
                    with
                      Some v, _ -> Error (EscapingTypeVar { var = v; typ = ty })
                    | None, Some ((orig, _) as r) ->
                        Error (RefinedTypeEscapes
                          { var = orig; refined = image r; typ = ty })
                    | None, None -> Ok ()
              ) (Ok ()) outer_metas in

              (* The refinement and the names of the pattern stay in this
                branch; everything else it solved stays solved. *)
              let local =
                List.map fst refined @ List.map snd refined @ names in
              let sbs = List.fold_left (fun s (k, ty) ->
                if Ident.contains_key k s || List.exists (Ident.equal k) local
                then s else Ident.add k ty s
              ) sbs (Ident.to_list branch_sbs) in
              Ok (clause, sbs))
  in
  go sbs [] branches

(** Type check new/comatch branches (codata introduction) *)
and infer_new_branches (ctx: tc_context) (sbs: subst) (dec: dec)
    (type_args: typ list) (branches: branch list)
    : (typed_clause list * subst, check_error) result =
  let rec go sbs acc = function
      [] -> Ok (List.rev acc, sbs)
    | ((_, _, _, body) as branch) :: rest ->
        let* (clause, sbs) = at_place body (one sbs branch) in
        go sbs (clause :: acc) rest
  and one sbs (xtor_name, ty_vars, tm_vars, body) =
        (match find_xtor dec xtor_name with
          None -> Error (UnboundXtor (dec.name, xtor_name))
        | Some xtor ->
            (* For codata introduction (new/comatch):
              ty_vars bind both quantified and existential type params.
              
              For example, with foldable(d) and fold: {d}{r} foldable(d) -> algebra(d)(r) -> r,
              a new branch like { fold{e}{t}(alg) => ... } binds e to d (quantified)
              and t to r (existential). *)
            let total_arity = List.length xtor.quantified + List.length xtor.existentials in
            if ty_vars <> [] && List.length ty_vars <> total_arity then
              Error (TypeArgArityMismatch
                { xtor = xtor_name
                ; expected = total_arity
                ; got = List.length ty_vars
                })
            else
              (* The type parameters of the xtor start out as metas *)
              let (params, param_sbs) =
                freshen_meta (xtor.quantified @ xtor.existentials) in
              let inst_args = List.map
                (chiral_map (apply_fresh_subst param_sbs)) xtor.argument_types in
              let inst_main = apply_fresh_subst param_sbs xtor.main in
              (* Unify main type with the codata type being constructed.
                This determines what the quantified vars should be.
                For foldable: fold's main is foldable(?d), unified with foldable(e) → ?d=e *)
              let* sbs = unify_or_error inst_main (Sgn (dec.name, type_args)) sbs in
              let* (ctx', sbs, ty_vars, _, names) =
                bind_pattern_tyvars ctx sbs params ty_vars in
              let inst_args' = List.map (chiral_map (apply_subst sbs)) inst_args in
              
              (* For codata destructors:
                Surface: dtor: {qi's} main -> argN -> ... -> arg0
                argument_types = [arg0; arg1; ...; argN]
                - arg0 is the codomain (result type)
                - the branch binds argN, ..., arg1, in the order of the surface *)
              let (result_ty, param_types) = match inst_args' with
                  [] -> (apply_subst sbs inst_main, [])  (* No arguments *)
                | arg0 :: rest -> (arg0, List.rev rest)
              in
              if List.length tm_vars <> List.length param_types then
                Error (XtorArityMismatch
                  { xtor = xtor_name
                  ; expected = List.length param_types
                  ; got = List.length tm_vars
                  })
              else
                let ctx' = extend_vars ctx' (List.combine tm_vars param_types) in
                let* (body', _, sbs) =
                  check ~why:(Returned (Path.basename xtor_name)) ctx' sbs
                    body result_ty in
                let* () = check_usage ctx' sbs body'
                  (List.combine tm_vars param_types) in
                let clause =
                  (xtor_name, ty_vars, tm_vars, resolve_names sbs names body') in
                Ok (clause, sbs))
  in
  go sbs [] branches

(* ========================================================================= *)
(* Top-Level Checking                                                        *)
(* ========================================================================= *)

(** Infer type of a term *)
let infer_term (ctx: tc_context) (tm: term) : (typed_term * typ, check_error) result =
  let* (tm', ty, _) = infer ctx Ident.emptytbl tm in
  Ok (tm', ty)

(** A type argument that was not written is known only at the end. It must
    fit the usage bound of its parameter, like a written one. Until the
    types are resolved, it is the one that is a bare meta-variable. The
    type variables that the term binds are in scope with their kinds. *)
let rec check_inferred (ctx: tc_context) (sbs: subst) (tm: typed_term)
    : (unit, check_error) result =
  let inferred = List.exists (function TMeta _ -> true | _ -> false) in
  let xtor_of dec_name xtor_name =
    let* dec = lookup_dec ctx dec_name in
    Option.to_result ~none:(UnboundXtor (dec_name, xtor_name))
      (find_xtor dec xtor_name) in
  let* () = match tm with
      TypedIns (t, (TMeta _ as arg), _, _) ->
        (match apply_subst sbs (get_type t) with
          Forall (x, k, _) -> check_instance ctx sbs (x, k) arg
        | _ -> Ok ())
    | TypedCtor (dec, name, type_args, _, result) when inferred type_args ->
        let* xtor = xtor_of dec name in
        check_ctor_instance ctx sbs xtor type_args result
    | TypedUnfold (_, _, (dec, name, type_args), _, _)
      when inferred type_args ->
        let* xtor = xtor_of dec name in
        check_ctor_instance ctx sbs xtor type_args
          (snd (instantiate_ctor xtor type_args))
    | TypedDtor (dec, name, type_args, _, _) when inferred type_args ->
        let* xtor = xtor_of dec name in
        check_instances ctx sbs xtor.existentials
          (existential_args xtor type_args)
    | _ -> Ok () in
  (* The type variables of a clause are the type parameters of its xtor *)
  let clauses ty =
    List.fold_left (fun acc (xtor_name, ty_vars, _, body) ->
      let* () = acc in
      let params = match apply_subst sbs ty with
          Sgn (dec_name, _) ->
            (match xtor_of dec_name xtor_name with
              Ok xtor -> xtor.quantified @ xtor.existentials
            | Error _ -> [])
        | _ -> [] in
      let bound =
        if List.length params = List.length ty_vars
        then List.map2 (fun v (_, k) -> (v, k)) ty_vars params else [] in
      check_inferred (extend_tyvars ctx bound) sbs body) (Ok ()) in
  match tm with
    TypedAll ((x, k), body, _) -> check_inferred (extend_tyvar ctx x k) sbs body
  | TypedMatch (scrut, cls, _) ->
      let* () = check_inferred ctx sbs scrut in
      clauses (get_type scrut) cls
  | TypedNew (cls, ty) -> clauses ty cls
  | _ ->
      List.fold_left (fun acc t -> let* () = acc in check_inferred ctx sbs t)
        (Ok ()) (subterms tm)

(** Type check a definition *)
let check_definition (ctx: tc_context) (def: term_def)
    : (typed_term_def, check_error) result =
  (* Add type parameters to context *)
  let* () = check_interface ctx (sig_of_def def) in
  let ctx = extend_tyvars ctx def.type_params in
  (* Add term parameters to context *)
  let ctx = extend_vars ctx (List.map (fun (v, t) -> (v, prd t)) def.term_params) in
  (* Check body against declared return type *)
  let* (body', _, sbs) =
    check ~why:Result_declared ctx Ident.emptytbl def.body def.return_type in
  let* () = check_usage ctx sbs body' def.term_params in
  let* () = check_inferred ctx sbs body' in
  (* Every type has to be known by now *)
  let unresolved = ref None in
  let body' = map_types (fun ty ->
    let ty = normal_form (resolve_metas sbs ty) in
    if !unresolved = None && metas_of ty <> [] then unresolved := Some ty;
    ty) body' in
  let* () = match !unresolved with
      Some ty -> Error (UnresolvedType ty) | None -> Ok () in
  Ok
    { name = def.name
    ; type_params = def.type_params
    ; term_params = def.term_params
    ; return_type = def.return_type
    ; body = body'
    ; origin = def.origin
    }