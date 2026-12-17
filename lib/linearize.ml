(**
  module: Linearize
  description: Translates from Focused to AXIL.

  Consider the following program in Focused. It receives an integer and
  a list and returns the same list with the integer prepended twice.

  def cons_twice(v: prd int, l0: prd list(int), k: cns list(int)) =
    let l1 = cons(v, l0);
    invoke k cons(v, l1)

  We insert an explicit substitution before each statement, where for every
  free variable in the statement we substitute this variable for itself in
  an order dictated by what variables the statement consumes. This will
  exchange and weaken variables appropriately. When a variable occurs free
  more than once, such as v here, we have to contract and rename it.

  def cons_twice(v: prd int, l0: prd list(int), k: cns list(int)) =
    substitute [v ← v, k ← k, v0 ← v, l0 ← l0];
    let l1 = cons(v0, l0);
    substitute [v ← v, l1 ← l1, k ← k];
    invoke k cons
*)

module FB = Focused.Types.FocusedBase
module FTy = Focused.Types.FocusedTypes
module FTm = Focused.Terms
module AB = Axil.Types.AxilBase
module ATy = Axil.Types.AxilTypes
module ATm = Axil.Terms
module Prim = Common.Types.Prim

(* ========================================================================= *)
(* Holes of External Type                                                    *)
(* ========================================================================= *)
(* An external value lives in a register, so an alloc at an external type has
   no block to fill. The value of such a lack is therefore boxed,
     lack(int)(b)  becomes  lack(boxed)(b),
   the destination is the one of the field of the box, and the value is
   unboxed where it leaves the lack. A float has its own box. *)

(* The box of a value of that type, and its constructor *)
let box_syms : Common.External.ext_type -> _ = function
    Float -> (Prim.boxed_float_sym, Prim.boxed_float_ctor_sym)
  | Int | Bool -> (Prim.boxed_sym, Prim.boxed_ctor_sym)

let boxed_typ (t: Common.External.ext_type) : FTy.typ =
  FTy.Sgn (fst (box_syms t), [])

let boxed_dec (t: Common.External.ext_type) : FTy.dec =
  { name = fst (box_syms t)
  ; data_sort = Common.Types.Data
  ; usage = Common.Uses.Unr
  ; param_kinds = []
  ; type_args = []
  ; xtors =
      [{ name = snd (box_syms t)
       ; quantified = []
       ; existentials = []
       ; argument_types = [FB.Prd (FTy.Ext t)]
       ; main = boxed_typ t
       ; original_index = 0
       }]
  }

(* The type of the boxed value, if the first argument of this (instantiated)
   declaration is one *)
let boxes_value (dec: FTy.dec) : Common.External.ext_type option =
  match dec.type_args with
    FTy.Ext t :: _
      when Common.Identifiers.Path.equal dec.name Prim.lack_sym -> Some t
  | _ -> None

(* ========================================================================= *)
(* Type/Dec Conversion                                                       *)
(* ========================================================================= *)
(* Focused and Axil types are structurally identical, just in different modules *)

let rec convert_typ (t: FTy.typ) : ATy.typ =
  match t with
    FTy.Base _ -> ATy.Base AB.Typ
  | FTy.Arrow (t1, t2) -> ATy.Arrow (convert_typ t1, convert_typ t2)
  | FTy.Ext e -> ATy.Ext e
  | FTy.TVar v -> ATy.TVar v
  | FTy.TMeta m -> ATy.TMeta m
  | FTy.TApp (head, args) -> ATy.TApp (convert_typ head, List.map convert_typ args)
  | FTy.Sgn (p, FTy.Ext t :: args)
      when Common.Identifiers.Path.equal p Prim.lack_sym ->
      ATy.Sgn (p, List.map convert_typ (boxed_typ t :: args))
  | FTy.Sgn (p, args) -> ATy.Sgn (p, List.map convert_typ args)
  | FTy.PromotedCtor (d, c, args) -> 
      ATy.PromotedCtor (d, c, List.map convert_typ args)
  | FTy.PromotedFun (f, args) ->
      ATy.PromotedFun (f, List.map convert_typ args)
  | FTy.Forall (v, k, body) -> 
      ATy.Forall (v, convert_typ k, convert_typ body)
  | FTy.Dest t ->
      ATy.Dest (convert_typ t)

let convert_chiral (ct: FTy.chiral_typ) : ATy.chiral_typ =
  match ct with
    FB.Prd t -> AB.Prd (convert_typ t) | FB.Cns t -> AB.Cns (convert_typ t)

let convert_xtor (x: FTy.xtor) : ATy.xtor =
  { ATy.name = x.FTy.name
  ; quantified = List.map (fun (v, k) -> (v, convert_typ k)) x.quantified
  ; existentials = List.map (fun (v, k) -> (v, convert_typ k)) x.existentials
  ; argument_types = List.map convert_chiral x.argument_types
  ; main = convert_typ x.main
  ; original_index = x.original_index
  }

let convert_dec (d: FTy.dec) : ATy.dec =
  let boxed = boxes_value d in
  let box_first convert boxed_one all =
    match boxed, all with
      Some t, _ :: rest -> boxed_one t :: List.map convert rest
    | _ -> List.map convert all
  in
  let convert_xtor (x: FTy.xtor) =
    { (convert_xtor x) with
      argument_types = box_first convert_chiral
        (fun t -> AB.Prd (convert_typ (boxed_typ t))) x.argument_types }
  in
  { ATy.name = d.FTy.name
  ; data_sort = d.data_sort
  ; usage = d.usage
  ; param_kinds = List.map convert_typ d.param_kinds
  ; type_args =
      box_first convert_typ (fun t -> convert_typ (boxed_typ t)) d.type_args
  ; xtors = List.map convert_xtor d.xtors
  }

let convert_decs (decs: FTy.dec Common.Identifiers.Path.tbl)
    : ATy.dec Common.Identifiers.Path.tbl =
  List.fold_left (fun decs t ->
    Common.Identifiers.Path.add (fst (box_syms t))
      (convert_dec (boxed_dec t)) decs)
    (Common.Identifiers.Path.map_tbl convert_dec decs)
    [Common.External.Int; Common.External.Float]

(* ========================================================================= *)
(* Variable Sets with Multiplicity                                           *)
(* ========================================================================= *)
(* We need to track how many times each variable is used to handle contraction *)

module VarSet = Set.Make(struct
  type t = Common.Identifiers.Ident.t
  let compare = Common.Identifiers.Ident.compare
end)

module VarMap = Map.Make(struct
  type t = Common.Identifiers.Ident.t
  let compare = Common.Identifiers.Ident.compare
end)

(* Count occurrences of each variable *)
let add_var (v: Common.Identifiers.Ident.t) (counts: int VarMap.t) : int VarMap.t =
  let n = try VarMap.find v counts with Not_found -> 0 in
  VarMap.add v (n + 1) counts

let add_vars (vs: Common.Identifiers.Ident.t list) (counts: int VarMap.t) : int VarMap.t =
  List.fold_left (fun acc v -> add_var v acc) counts vs

let merge_counts (c1: int VarMap.t) (c2: int VarMap.t) : int VarMap.t =
  VarMap.merge (fun _ a b ->
    match a, b with
      Some x, Some y -> Some (max x y)  (* For branches, take max *)
    | Some x, None -> Some x
    | None, Some y -> Some y
    | None, None -> None
  ) c1 c2

(* ========================================================================= *)
(* Free Variables                                                            *)
(* ========================================================================= *)
(* Compute free variables with multiplicities *)

let rec free_vars_cmd (cmd: FTm.command) : int VarMap.t =
  match cmd with
    FTm.Let (v, _dec, _xtor, args, body) ->
      let body_fv = free_vars_cmd body in
      let body_fv' = VarMap.remove v body_fv in
      add_vars args body_fv'
  | FTm.Switch (v, _dec, branches) ->
      let branch_fvs = List.map free_vars_branch branches in
      let merged = List.fold_left merge_counts VarMap.empty branch_fvs in
      add_var v merged
  | FTm.New (v, _dec, branches, body) ->
      let body_fv = free_vars_cmd body in
      let body_fv' = VarMap.remove v body_fv in
      let branch_fvs = List.map free_vars_branch branches in
      let merged = List.fold_left merge_counts body_fv' branch_fvs in
      merged
  | FTm.Invoke (v, _dec, _xtor, args) ->
      add_var v (add_vars args VarMap.empty)
  | FTm.Jump (_label, args) ->
      add_vars args VarMap.empty
  | FTm.Join _ -> failwith "Linearize: a join that is not lifted"
  | FTm.Axiom (_ty, v, k) ->
      add_vars [v; k] VarMap.empty
  | FTm.AxiomDest (_ty, v, k) ->
      add_vars [v; k] VarMap.empty
  | FTm.Lit (_n, v, body) ->
      let body_fv = free_vars_cmd body in
      VarMap.remove v body_fv
  | FTm.NewInt (_ty, k, v, branch, cont) ->
      let branch_fv = free_vars_cmd branch in
      let branch_fv' = VarMap.remove v branch_fv in
      let cont_fv = free_vars_cmd cont in
      let cont_fv' = VarMap.remove k cont_fv in
      merge_counts branch_fv' cont_fv'
  | FTm.NewDest (k, d, _ty, branch, cont) ->
      let branch_fv = free_vars_cmd branch in
      let branch_fv' = VarMap.remove d branch_fv in
      let cont_fv = free_vars_cmd cont in
      let cont_fv' = VarMap.remove k cont_fv in
      merge_counts branch_fv' cont_fv'
  | FTm.Binop (_op, x, y, r, body) ->
      let body_fv = free_vars_cmd body in
      let body_fv' = VarMap.remove r body_fv in
      add_vars (x :: Common.External.operand_vars y) body_fv'
  | FTm.Unop (_op, x, r, body) ->
      let body_fv = free_vars_cmd body in
      let body_fv' = VarMap.remove r body_fv in
      add_var x body_fv'
  | FTm.Extern (_name, args, r, body) ->
      let body_fv = free_vars_cmd body in
      let body_fv' = VarMap.remove r body_fv in
      add_vars args body_fv'
  | FTm.If (test, then_cmd, else_cmd) ->
      let then_fv = free_vars_cmd then_cmd in
      let else_fv = free_vars_cmd else_cmd in
      add_vars (Common.External.test_vars test) (merge_counts then_fv else_fv)
  | FTm.Ret (_ty, v) ->
      add_var v VarMap.empty
  | FTm.End ->
      VarMap.empty

  (* Destination primitives *)
  | FTm.Alloc (v, d, _ty, body) ->
      let body_fv = free_vars_cmd body in
      let body_fv' = VarMap.remove v body_fv in
      VarMap.remove d body_fv'
  | FTm.Fill (d, v, _ty, body) ->
      let body_fv = free_vars_cmd body in
      add_vars [d; v] body_fv
  | FTm.Unfold (xi_vars, d, _dec, _xtor, body) ->
      let body_fv = free_vars_cmd body in
      let body_fv' = List.fold_left (fun acc x -> VarMap.remove x acc) body_fv xi_vars in
      add_var d body_fv'
  | FTm.Take (p, v, _ty, body) ->
      add_var p (VarMap.remove v (free_vars_cmd body))
  | FTm.Put (p, v, _ty, body) ->
      add_vars [p; v] (free_vars_cmd body)

and free_vars_branch ((_, ty_vars, term_vars, body): FTm.branch) : int VarMap.t =
  let body_fv = free_vars_cmd body in
  (* Remove bound type and term variables *)
  let fv = List.fold_left (fun acc v -> VarMap.remove v acc) body_fv ty_vars in
  List.fold_left (fun acc v -> VarMap.remove v acc) fv term_vars

(* Straight code up to the end of the program, as after Unsafe.abort *)
let rec ends_program (cmd: FTm.command) : bool =
  match cmd with
    FTm.End -> true
  | FTm.Lit (_, _, body) | FTm.Binop (_, _, _, _, body)
  | FTm.Unop (_, _, _, body) | FTm.Extern (_, _, _, body) -> ends_program body
  | _ -> false

(* ========================================================================= *)
(* Linearization State                                                       *)
(* ========================================================================= *)

type state = 
  { fresh_counter: int ref
  ; var_types: FTy.chiral_typ Common.Identifiers.Ident.tbl
  }

let mk_state (var_types: FTy.chiral_typ Common.Identifiers.Ident.tbl) : state =
  { fresh_counter = ref 0
  ; var_types
  }

let fresh_var (st: state) (base: Common.Identifiers.Ident.t) : Common.Identifiers.Ident.t =
  let n = !(st.fresh_counter) in
  st.fresh_counter := n + 1;
  Common.Identifiers.Ident.mk (Common.Identifiers.Ident.name base ^ "_" ^ string_of_int n)

(* ========================================================================= *)
(* Substitution Generation                                                   *)
(* ========================================================================= *)
(* 
  Build a substitution that reorders the current context to put consumed
  variables at the head in the required order, followed by remaining vars.
  
  The substitution expresses: for each position in new context, which 
  variable from old context goes there.
  
  For ordered linear logic, even if names stay the same, order matters!
  We also handle contraction: if a variable is consumed but also needed
  in the continuation, we make a copy.
*)
(*
  Build reordering substitution with contraction support.
  current_ctx: the actual ordered context (list of vars in current order)
  consumed: variables that need to be at head (in required order) - will be removed after
  fv: free variables with multiplicities (for the whole command including continuations)
  continuation_fv: free variables needed AFTER the consumed vars are used
  
  Returns: (substitution, new_ctx after substitution but before consumption, copy_map)
  where copy_map maps original var -> copy var for vars that were contracted
*)

(* A variable consumed more than once gets a fresh name per further occurrence *)
let distinct_targets (st: state) (consumed: Common.Identifiers.Ident.t list)
    : (Common.Identifiers.Ident.t * Common.Identifiers.Ident.t) list =
  let rec go seen = function
      [] -> []
    | v :: rest when VarSet.mem v seen -> (fresh_var st v, v) :: go seen rest
    | v :: rest -> (v, v) :: go (VarSet.add v seen) rest
  in
  go VarSet.empty consumed

(* The names of the consumed variables after the reordering *)
let consumed_names (consumed: Common.Identifiers.Ident.t list)
    (subst: (Common.Identifiers.Ident.t * Common.Identifiers.Ident.t) list) =
  List.filteri (fun i _ -> i < List.length consumed) (List.map fst subst)

let build_reordering_with_contraction
    (st: state)
    (current_ctx: Common.Identifiers.Ident.t list)
    (consumed: Common.Identifiers.Ident.t list)
    (continuation_fv: int VarMap.t)
    : (Common.Identifiers.Ident.t * Common.Identifiers.Ident.t) list 
      * Common.Identifiers.Ident.t list
      * Common.Identifiers.Ident.t VarMap.t =
  (* Figure out which consumed vars are also needed in continuation (require contraction) *)
  let consumed_set = VarSet.of_list consumed in
  let needs_copy = VarSet.filter (fun v -> VarMap.mem v continuation_fv) consumed_set in
  
  (* For vars that need contraction, we'll create copies that go into the tail *)
  let copy_names = ref VarMap.empty in
  let get_copy_name v =
    match VarMap.find_opt v !copy_names with
      Some name -> name
    | None ->
        let name = fresh_var st v in
        copy_names := VarMap.add v name !copy_names;
        name
  in
  
  (* Build consumed part - these go at head and will be consumed *)
  let consumed_pairs = distinct_targets st consumed in
  
  (* Build tail part:
    1. First, copies of consumed vars that are also needed in continuation
    2. Then, remaining vars from context that weren't consumed *)
  let copy_pairs = VarSet.fold (fun v acc ->
    (get_copy_name v, v) :: acc
  ) needs_copy [] in
  
  let tail_pairs = List.filter_map (fun v ->
    if VarSet.mem v consumed_set then None  (* Already consumed, handled by copy_pairs if needed *)
    else if VarMap.mem v continuation_fv then Some (v, v)  (* Still needed *)
    else None  (* Weakening - drop unused *)
  ) current_ctx in
  
  let subst = consumed_pairs @ (List.rev copy_pairs) @ tail_pairs in
  let new_ctx = List.map fst subst in
  (subst, new_ctx, !copy_names)

(* Simple build_reordering without contraction - for commands where consumed vars
  don't need to survive (like Let args, Invoke args, etc.) *)
let build_reordering 
    (st: state)
    (current_ctx: Common.Identifiers.Ident.t list)
    (consumed: Common.Identifiers.Ident.t list)
    (fv: int VarMap.t)
    : (Common.Identifiers.Ident.t * Common.Identifiers.Ident.t) list * Common.Identifiers.Ident.t list =
  let consumed_set = VarSet.of_list consumed in
  
  (* Build consumed part *)
  let consumed_pairs = distinct_targets st consumed in
  
  (* Build tail part *)
  let tail_pairs = List.filter_map (fun v ->
    if VarSet.mem v consumed_set then None
    else if VarMap.mem v fv then Some (v, v)
    else None
  ) current_ctx in
  
  let subst = consumed_pairs @ tail_pairs in
  let new_ctx = List.map fst subst in
  (subst, new_ctx)

(* Check if substitution is a no-op (identity permutation with no weakening) *)
let is_identity_reordering 
    (current_ctx: Common.Identifiers.Ident.t list)
    (subst: (Common.Identifiers.Ident.t * Common.Identifiers.Ident.t) list) : bool =
  (* Identity requires:
    1. Same length (no weakening)
    2. Same order (no exchange)
    3. Same names (no renaming for contraction) *)
  if List.length subst <> List.length current_ctx then
    false  (* Different length means weakening occurred *)
  else
    let subst_order = List.map snd subst in  (* Original var names in new order *)
    (* Check order matches and names are unchanged *)
    List.for_all2 Common.Identifiers.Ident.equal subst_order current_ctx &&
    List.for_all (fun (new_v, old_v) -> Common.Identifiers.Ident.equal new_v old_v) subst

(* Wrap command with substitution if reordering is needed. An empty
  substitution drops every variable: only for an empty context is it none. *)
let wrap_with_reordering 
    (current_ctx: Common.Identifiers.Ident.t list)
    (subst: (Common.Identifiers.Ident.t * Common.Identifiers.Ident.t) list)
    (cmd: ATm.command) : ATm.command =
  if is_identity_reordering current_ctx subst then cmd
  else ATm.Substitute (subst, cmd)

(* Apply rename_map to a variable reference: if v is renamed, return its actual context name *)
let apply_rename (rename_map: Common.Identifiers.Ident.t VarMap.t) (v: Common.Identifiers.Ident.t) =
  match VarMap.find_opt v rename_map with
  | Some actual -> actual
  | None -> v

(* Apply rename_map to a list of variables *)
let apply_rename_list (rename_map: Common.Identifiers.Ident.t VarMap.t) (vs: Common.Identifiers.Ident.t list) =
  List.map (apply_rename rename_map) vs

(* Names that resolved to a copied variable now resolve to its copy *)
let redirect_renames (copy_map: Common.Identifiers.Ident.t VarMap.t)
    (rename_map: Common.Identifiers.Ident.t VarMap.t) =
  VarMap.fold VarMap.add copy_map (VarMap.map (apply_rename copy_map) rename_map)

(* What consuming variables at the head takes: the reordering that puts
  them there, the context that is left, and the names for the body. One
  that the body still needs is copied first. body_fv are the free variables
  of the body, not renamed yet. *)
let consume (st: state) (ctx: Common.Identifiers.Ident.t list)
    (rename_map: Common.Identifiers.Ident.t VarMap.t)
    (consumed: Common.Identifiers.Ident.t list) (body_fv: int VarMap.t) =
  let body_fv = VarMap.fold (fun x count acc ->
    VarMap.add (apply_rename rename_map x) count acc
  ) body_fv VarMap.empty in
  let (subst, new_ctx, copy_map) =
    build_reordering_with_contraction st ctx consumed body_fv in
  let consumed_set = VarSet.of_list consumed in
  let remaining_ctx = List.filter (fun x ->
    not (VarSet.mem x consumed_set)
  ) new_ctx in
  (subst, remaining_ctx, redirect_renames copy_map rename_map)

(* ========================================================================= *)
(* Command Translation                                                       *)
(* ========================================================================= *)

(* rename_map: maps FTm variable names -> actual context names (for contracted copies) *)
let rec linearize_cmd (st: state) (ctx: Common.Identifiers.Ident.t list) 
    (rename_map: Common.Identifiers.Ident.t VarMap.t)
    (cmd: FTm.command) : ATm.command =
  (* Compute free vars with FTm names, then map to actual ctx names *)
  let fv_ftm = free_vars_cmd cmd in
  let fv = VarMap.fold (fun v count acc ->
    VarMap.add (apply_rename rename_map v) count acc
  ) fv_ftm VarMap.empty in
  (* Where the program ends nothing is dropped: a linear value could not be *)
  let fv =
    if ends_program cmd then
      List.fold_left (fun acc v ->
        if VarMap.mem v acc then acc else VarMap.add v 1 acc) fv ctx
    else fv in
  match cmd with
  (* let v = m(args); s
    Consumes: args (captured_ctx)
    Continues with: remaining_ctx (plus v prepended)
    
    SPLIT CONTEXT:
    - captured_ctx = actual_args (move to data value, not copied)
    - remaining_ctx = ctx minus captured_ctx (continues to body)
    
    Important: args may be used multiple times if they have unrestricted types.
    If an arg is also free in body, we need contraction to make a copy.
    The copy stays in context but body still references original name,
    so we extend rename_map with orig -> copy for the body. *)
    FTm.Let (v, dec, xtor, args, body) ->
      (* Map FTm arg names to actual context names *)
      let actual_args = apply_rename_list rename_map args in
      let body_fv_ftm = free_vars_cmd body in
      let continuation_fv = VarMap.fold (fun v count acc ->
        if Common.Identifiers.Ident.equal v (fst (v, ())) then 
          VarMap.add (apply_rename rename_map v) count acc
        else
          VarMap.add (apply_rename rename_map v) count acc
      ) (VarMap.remove v body_fv_ftm) VarMap.empty in
      (* Use contraction if any arg is also needed in continuation *)
      let (subst, new_ctx, copy_map) = build_reordering_with_contraction st ctx actual_args continuation_fv in
      let body_rename_map = redirect_renames copy_map rename_map in
      (* SPLIT CONTEXT: captured = args, remaining = what's left *)
      let captured_ctx = consumed_names actual_args subst in
      let args_set = VarSet.of_list captured_ctx in
      let remaining_ctx = List.filter (fun x -> not (VarSet.mem x args_set)) new_ctx in
      let body_ctx = v :: remaining_ctx in
      let body' = linearize_cmd st body_ctx body_rename_map body in
      wrap_with_reordering ctx subst (ATm.Let 
        { v
        ; dec = convert_dec dec
        ; xtor
        ; captured_ctx
        ; remaining_ctx
        ; body = body'
        })

  (* switch v { branches }
    Consumes: v (at head)
    Each branch gets its bound vars prepended to remaining context *)
  | FTm.Switch (v, dec, branches) ->
      let actual_v = apply_rename rename_map v in
      (* v is consumed; a branch that still needs it gets a copy *)
      let branch_fv = VarMap.fold (fun x count acc ->
        VarMap.add (apply_rename rename_map x) count acc
      ) (List.fold_left (fun acc br ->
          merge_counts acc (free_vars_branch br)) VarMap.empty branches)
        VarMap.empty in
      let (subst, new_ctx, copy_map) =
        build_reordering_with_contraction st ctx [actual_v] branch_fv in
      let branch_rename_map = redirect_renames copy_map rename_map in
      (* After consuming v, branches get term_vars prepended to remaining *)
      let remaining_ctx = List.filter (fun x ->
        not (Common.Identifiers.Ident.equal x actual_v)
      ) new_ctx in
      let branches' =
        List.map (linearize_branch st remaining_ctx branch_rename_map) branches in
      wrap_with_reordering ctx subst (ATm.Switch (actual_v, convert_dec dec, branches'))

  (* new v = { branches }; s
    
    MOVE SEMANTICS (from Coder.idr):
    - captured_ctx (bs) = vars needed by methods (stored in closure)
    - remaining_ctx (as) = vars needed by body continuation
    
    store bs as
    - Stores captured (bs) values with remaining (as) as tail context
    - Block pointer ends up at fresh_location1(as) = position len(remaining)
    - Body runs in (Con t :: as) = v :: remaining_ctx
    - Methods run in bs = captured_ctx (with method args appended)
    
    CONTRACTION: If a var is needed by BOTH methods AND body (e.g., integers),
    we must duplicate it via contraction. The original goes to captured_ctx,
    a copy goes to remaining_ctx for the body.
    
    Methods run in captured_ctx @ args. *)
  | FTm.New (v, dec, branches, body) ->
      (* Compute FVs of method bodies (in FTm name space) *)
      let method_fvs_ftm = List.fold_left (fun acc br -> 
        merge_counts acc (free_vars_branch br)
      ) VarMap.empty branches in
      (* Convert method FVs to actual ctx names *)
      let method_fvs_renamed = VarMap.fold (fun k count acc ->
        VarMap.add (apply_rename rename_map k) count acc
      ) method_fvs_ftm VarMap.empty in
      
      (* Compute FVs of body (in FTm name space, excluding v) *)
      let body_fvs_ftm = VarMap.remove v (free_vars_cmd body) in
      (* Convert body FVs to actual ctx names *)
      let body_fvs_renamed = VarMap.fold (fun k count acc ->
        VarMap.add (apply_rename rename_map k) count acc
      ) body_fvs_ftm VarMap.empty in
      
      (* captured_ctx (bs) = vars free in methods *)
      let captured_ctx = List.filter (fun x ->
        VarMap.mem x method_fvs_renamed
      ) ctx in
      
      (* Use contraction for vars needed by BOTH methods and body.
        - captured_ctx goes to head (for methods)
        - body_fvs_renamed tells us what body needs (for contraction) *)
      let (subst, new_ctx, copy_map) = 
        build_reordering_with_contraction st ctx captured_ctx body_fvs_renamed in
      
      let body_rename_map = redirect_renames copy_map rename_map in
      
      (* remaining_ctx = vars free in body (after applying copy_map) *)
      let remaining_ctx = List.filter (fun x ->
        VarMap.mem x body_fvs_renamed || VarMap.exists (fun _ c -> 
          Common.Identifiers.Ident.equal c x) copy_map
      ) new_ctx in
      (* Filter out the captured vars from remaining *)
      let captured_set = VarSet.of_list captured_ctx in
      let remaining_ctx = List.filter (fun x -> 
        not (VarSet.mem x captured_set)
      ) remaining_ctx in
      
      (* Methods run in captured_ctx *)
      let branches' = List.map (linearize_method st captured_ctx rename_map) branches in
      (* Body runs in v :: remaining_ctx *)
      let body' = linearize_cmd st (v :: remaining_ctx) body_rename_map body in
      wrap_with_reordering ctx subst (ATm.New 
        { v
        ; dec = convert_dec dec
        ; captured_ctx
        ; remaining_ctx
        ; branches = branches'
        ; body = body'
        })

  (* invoke v m(args)
    Consumes: v at head, then args
    args stay at tail positions and captured env is at head *)
  | FTm.Invoke (v, dec, xtor, args) ->
      let actual_v = apply_rename rename_map v in
      let actual_args = apply_rename_list rename_map args in
      let consumed = [actual_v] @ actual_args in
      let (subst, _) = build_reordering st ctx consumed fv in
      let names = consumed_names consumed subst in
      wrap_with_reordering ctx subst
        (ATm.Invoke (List.hd names, convert_dec dec, xtor, List.tl names))

  (* jump l(args) - terminal, consumes args *)
  | FTm.Jump (label, args) ->
      let actual_args = apply_rename_list rename_map args in
      let (subst, _) = build_reordering st ctx actual_args fv in
      wrap_with_reordering ctx subst
        (ATm.Jump (label, consumed_names actual_args subst))

  | FTm.Join _ -> failwith "Linearize: a join that is not lifted"

  | FTm.Axiom (ty, v, k) ->
      let actual_v = apply_rename rename_map v in
      let actual_k = apply_rename rename_map k in
      (* Order [k; v] so that after substitute:
        - k at position 1 → r1 = X5 (this), r2 = X6 (code)  
        - v at position 0 → r2 = X4 (arg)
        This matches the calling convention for methods with 1 arg,
        so CAxiom only needs to save code ptr and branch. *)
      let (subst, _) = build_reordering st ctx [actual_k; actual_v] fv in
      wrap_with_reordering ctx subst (ATm.Axiom (ty, actual_v, actual_k))

  | FTm.AxiomDest (ty, v, k) ->
      let actual_v = apply_rename rename_map v in
      let actual_k = apply_rename rename_map k in
      (* Same ordering as Axiom for consistency with single-arg calling convention *)
      let (subst, _) = build_reordering st ctx [actual_k; actual_v] fv in
      wrap_with_reordering ctx subst (ATm.AxiomDest (convert_typ ty, actual_v, actual_k))

  | FTm.Lit (n, v, body) ->
      let (subst, new_ctx) = build_reordering st ctx [] fv in
      let body' = linearize_cmd st (v :: new_ctx) rename_map body in
      wrap_with_reordering ctx subst (ATm.Lit (n, v, body'))

  | FTm.Binop (op, x, y, r, body) ->
      let actual_x = apply_rename rename_map x in
      let actual_y =
        Common.External.map_operand (apply_rename rename_map) y in
      (* An operator does NOT consume x and y - unrestricted discipline for primitives.
        Just need x, y present in context; r is prepended for body *)
      let (subst, new_ctx) = build_reordering st ctx [] fv in
      let body' = linearize_cmd st (r :: new_ctx) rename_map body in
      wrap_with_reordering ctx subst (ATm.Binop (op, actual_x, actual_y, r, body'))

  | FTm.Unop (op, x, r, body) ->
      let actual_x = apply_rename rename_map x in
      let (subst, new_ctx) = build_reordering st ctx [] fv in
      let body' = linearize_cmd st (r :: new_ctx) rename_map body in
      wrap_with_reordering ctx subst (ATm.Unop (op, actual_x, r, body'))

  (* Like an operator, a call of C does not consume its arguments *)
  | FTm.Extern (name, args, r, body) ->
      let actual_args = apply_rename_list rename_map args in
      let (subst, new_ctx) = build_reordering st ctx [] fv in
      let body' = linearize_cmd st (r :: new_ctx) rename_map body in
      wrap_with_reordering ctx subst
        (ATm.Extern (name, actual_args, r, body'))

  (* NewInt(ty, k, v, branch, cont) - continuation for an int or a float
    Similar to New, we need contraction for vars used in both branch and cont
    with move semantics.
    - branch captures vars free in branch body (stored in closure)
    - cont continues with remaining vars + k
    - If a var is free in both, we duplicate via contraction *)
  | FTm.NewInt (ty, k, v, branch, cont) ->
      (* Compute FVs of branch (excluding v which is bound) *)
      let branch_fvs_ftm = VarMap.remove v (free_vars_cmd branch) in
      let branch_fvs_renamed = VarMap.fold (fun x count acc ->
        VarMap.add (apply_rename rename_map x) count acc
      ) branch_fvs_ftm VarMap.empty in
      
      (* Compute FVs of cont (excluding k which is bound) *)
      let cont_fvs_ftm = VarMap.remove k (free_vars_cmd cont) in
      let cont_fvs_renamed = VarMap.fold (fun x count acc ->
        VarMap.add (apply_rename rename_map x) count acc
      ) cont_fvs_ftm VarMap.empty in
      
      (* Captured = vars free in branch *)
      let captured_ctx = List.filter (fun x ->
        VarMap.mem x branch_fvs_renamed
      ) ctx in
      
      (* Use contraction for vars needed by BOTH branch and cont *)
      let (subst, new_ctx, copy_map) = 
        build_reordering_with_contraction st ctx captured_ctx cont_fvs_renamed in
      
      let cont_rename_map = redirect_renames copy_map rename_map in
      
      (* Remaining = vars free in cont (including copies) *)
      let remaining_ctx = List.filter (fun x ->
        VarMap.mem x cont_fvs_renamed || VarMap.exists (fun _ c -> 
          Common.Identifiers.Ident.equal c x) copy_map
      ) new_ctx in
      let captured_set = VarSet.of_list captured_ctx in
      let remaining_ctx = List.filter (fun x -> 
        not (VarSet.mem x captured_set)
      ) remaining_ctx in
      
      (* Branch runs in captured_ctx @ [v] - v at TAIL like method args *)
      let branch' = linearize_cmd st (captured_ctx @ [v]) rename_map branch in
      (* Cont runs in k :: remaining_ctx *)
      let cont' = linearize_cmd st (k :: remaining_ctx) cont_rename_map cont in
      wrap_with_reordering ctx subst (ATm.NewInt 
        { ty
        ; k
        ; v
        ; captured_ctx
        ; remaining_ctx
        ; branch = branch'
        ; cont = cont'
        })

  | FTm.If (test, then_cmd, else_cmd) ->
      let actual_test =
        Common.External.map_test (apply_rename rename_map) test in
      (* If does NOT consume what it tests - unrestricted discipline for
        primitives. Both branches get the same context, with that in it *)
      let (subst, new_ctx) = build_reordering st ctx [] fv in
      let then' = linearize_cmd st new_ctx rename_map then_cmd in
      let else' = linearize_cmd st new_ctx rename_map else_cmd in
      wrap_with_reordering ctx subst (ATm.If (actual_test, then', else'))

  (* NewDest(k, d, ty, branch, cont) - destination continuation
    Like NewInt but for dest(ty) type. *)
  | FTm.NewDest (k, d, ty, branch, cont) ->
      (* Compute FVs of branch (excluding d which is bound) *)
      let branch_fvs_ftm = VarMap.remove d (free_vars_cmd branch) in
      let branch_fvs_renamed = VarMap.fold (fun x count acc ->
        VarMap.add (apply_rename rename_map x) count acc
      ) branch_fvs_ftm VarMap.empty in
      
      (* Compute FVs of cont (excluding k which is bound) *)
      let cont_fvs_ftm = VarMap.remove k (free_vars_cmd cont) in
      let cont_fvs_renamed = VarMap.fold (fun x count acc ->
        VarMap.add (apply_rename rename_map x) count acc
      ) cont_fvs_ftm VarMap.empty in
      
      (* Captured = vars free in branch *)
      let captured_ctx = List.filter (fun x ->
        VarMap.mem x branch_fvs_renamed
      ) ctx in
      
      (* Use contraction for vars needed by BOTH branch and cont *)
      let (subst, new_ctx, copy_map) = 
        build_reordering_with_contraction st ctx captured_ctx cont_fvs_renamed in
      
      let cont_rename_map = redirect_renames copy_map rename_map in
      
      (* Remaining = vars free in cont (including copies) *)
      let remaining_ctx = List.filter (fun x ->
        VarMap.mem x cont_fvs_renamed || VarMap.exists (fun _ c -> 
          Common.Identifiers.Ident.equal c x) copy_map
      ) new_ctx in
      let captured_set = VarSet.of_list captured_ctx in
      let remaining_ctx = List.filter (fun x -> 
        not (VarSet.mem x captured_set)
      ) remaining_ctx in
      
      (* Branch runs in captured_ctx @ [d] - d at TAIL like method args *)
      let branch' = linearize_cmd st (captured_ctx @ [d]) rename_map branch in
      (* Cont runs in k :: remaining_ctx *)
      let cont' = linearize_cmd st (k :: remaining_ctx) cont_rename_map cont in
      wrap_with_reordering ctx subst (ATm.NewDest 
        { k
        ; d
        ; ty = convert_typ ty
        ; captured_ctx
        ; remaining_ctx
        ; branch = branch'
        ; cont = cont'
        })

  (* Destination primitives *)
  | FTm.Alloc (v, d, ty, body) ->
      (* Nothing consumed; d and v are bound for body (d at head, v second) *)
      let (subst, new_ctx) = build_reordering st ctx [] fv in
      let body' = linearize_cmd st (d :: v :: new_ctx) rename_map body in
      wrap_with_reordering ctx subst (ATm.Alloc (v, d, convert_typ ty, body'))

  | FTm.Fill (d, v, ty, body) ->
      let actual_d = apply_rename rename_map d in
      let actual_v = apply_rename rename_map v in
      (* d and v are consumed; one that the body still needs is copied first *)
      let (subst, remaining_ctx, body_rename_map) =
        consume st ctx rename_map [actual_d; actual_v] (free_vars_cmd body) in
      let body' = linearize_cmd st remaining_ctx body_rename_map body in
      wrap_with_reordering ctx subst (ATm.Fill (actual_d, actual_v, convert_typ ty, body'))

  | FTm.Unfold (xi_vars, d, dec, xtor, body) ->
      let actual_d = apply_rename rename_map d in
      (* d is linear (consumed); xi_vars are bound for body *)
      let (subst, new_ctx) = build_reordering st ctx [actual_d] fv in
      let remaining_ctx = List.filter (fun x ->
        not (Common.Identifiers.Ident.equal x actual_d)
      ) new_ctx in
      let body' = linearize_cmd st (xi_vars @ remaining_ctx) rename_map body in
      wrap_with_reordering ctx subst (ATm.Unfold (xi_vars, actual_d, convert_dec dec, xtor, body'))

  | FTm.Take (p, v, ty, body) ->
      let (subst, remaining_ctx, body_rename_map) =
        consume st ctx rename_map [apply_rename rename_map p]
          (VarMap.remove v (free_vars_cmd body)) in
      let body' = linearize_cmd st (v :: remaining_ctx) body_rename_map body in
      wrap_with_reordering ctx subst
        (ATm.Take (apply_rename rename_map p, v, convert_typ ty, body'))

  | FTm.Put (p, v, ty, body) ->
      let actual_p = apply_rename rename_map p in
      let actual_v = apply_rename rename_map v in
      let (subst, remaining_ctx, body_rename_map) =
        consume st ctx rename_map [actual_p; actual_v] (free_vars_cmd body) in
      let body' = linearize_cmd st remaining_ctx body_rename_map body in
      wrap_with_reordering ctx subst
        (ATm.Put (actual_p, actual_v, convert_typ ty, body'))

  | FTm.Ret (ty, v) ->
      let actual_v = apply_rename rename_map v in
      let (subst, _) = build_reordering st ctx [actual_v] fv in
      wrap_with_reordering ctx subst (ATm.Ret (convert_typ ty, actual_v))

  | FTm.End ->
      ATm.End

and linearize_branch (st: state) (ctx: Common.Identifiers.Ident.t list) 
    (rename_map: Common.Identifiers.Ident.t VarMap.t)
    ((xtor, ty_vars, term_vars, body): FTm.branch) : ATm.branch =
  (* Branch context for clauses: term_vars prepended to ctx (args @ tail) *)
  let branch_ctx = term_vars @ ctx in
  let body' = linearize_cmd st branch_ctx rename_map body in
  (xtor, ty_vars, term_vars, body')

(** Linearize a method branch for New (codata).
    Method body runs in captured @ args.
    This is ctx @ term_vars where ctx is the captured context. *)
and linearize_method (st: state) (captured_ctx: Common.Identifiers.Ident.t list) 
    (rename_map: Common.Identifiers.Ident.t VarMap.t)
    ((xtor, ty_vars, term_vars, body): FTm.branch) : ATm.branch =
  (* Method context: captured_ctx @ term_vars (as ++ cs) *)
  let branch_ctx = captured_ctx @ term_vars in
  let body' = linearize_cmd st branch_ctx rename_map body in
  (xtor, ty_vars, term_vars, body')

(* ========================================================================= *)
(* Definition Translation                                                    *)
(* ========================================================================= *)

(* boxed: the variables in scope that hold a boxed value, with its type *)
let rec box_holes (boxed: Common.External.ext_type VarMap.t)
    (cmd: FTm.command) : FTm.command =
  (* The variables the statement itself reads as plain values *)
  let plain_uses = match cmd with
      FTm.Let (_, dec, _, args, _) | FTm.Invoke (_, dec, _, args) ->
        if boxes_value dec <> None then List.tl args else args
    | FTm.Jump (_, args) | FTm.Extern (_, args, _, _) -> args
    | FTm.Binop (_, x, y, _, _) -> x :: Common.External.operand_vars y
    | FTm.Put (p, v, _, _) -> [p; v]
    | FTm.If (test, _, _) -> Common.External.test_vars test
    | FTm.Unop (_, v, _, _) | FTm.Axiom (_, v, _)
    | FTm.Fill (_, v, _, _) | FTm.Ret (_, v) | FTm.Take (v, _, _, _) -> [v]
    | _ -> []
  in
  match List.find_opt (fun v -> VarMap.mem v boxed) plain_uses with
    Some v ->
      let n = Common.Identifiers.Ident.fresh () in
      let t = VarMap.find v boxed in
      FTm.Switch (v, boxed_dec t, [(snd (box_syms t), [], [n],
        box_holes (VarMap.remove v boxed) (Focused.Reduce.subst_var v n cmd))])
  | None ->
      let go = box_holes boxed in
      let branch dec (xtor, ty_vars, term_vars, body) =
        let boxed = match term_vars, boxes_value dec with
            v :: _, Some t -> VarMap.add v t boxed
          | _ -> boxed
        in
        (xtor, ty_vars, term_vars, box_holes boxed body)
      in
      match cmd with
        FTm.Alloc (v, d, FTy.Ext t, body) ->
          let root = Common.Identifiers.Ident.fresh () in
          FTm.Alloc (v, root, boxed_typ t,
            FTm.Unfold ([d], root, boxed_dec t, snd (box_syms t),
              box_holes (VarMap.add v t boxed) body))
      | FTm.Alloc (v, d, ty, body) -> FTm.Alloc (v, d, ty, go body)
      | FTm.Let (v, dec, xtor, args, body) ->
          FTm.Let (v, dec, xtor, args, go body)
      | FTm.Switch (v, dec, branches) ->
          FTm.Switch (v, dec, List.map (branch dec) branches)
      | FTm.New (v, dec, branches, body) ->
          FTm.New (v, dec, List.map (branch dec) branches, go body)
      | FTm.Lit (n, v, body) -> FTm.Lit (n, v, go body)
      | FTm.NewInt (t, k, v, branch, cont) ->
          FTm.NewInt (t, k, v, go branch, go cont)
      | FTm.NewDest (k, d, ty, branch, cont) ->
          FTm.NewDest (k, d, ty, go branch, go cont)
      | FTm.Binop (op, x, y, r, body) -> FTm.Binop (op, x, y, r, go body)
      | FTm.Unop (op, x, r, body) -> FTm.Unop (op, x, r, go body)
      | FTm.Extern (name, args, r, body) ->
          FTm.Extern (name, args, r, go body)
      | FTm.If (v, then_cmd, else_cmd) ->
          FTm.If (v, go then_cmd, go else_cmd)
      | FTm.Fill (d, v, ty, body) -> FTm.Fill (d, v, ty, go body)
      | FTm.Unfold (xi_vars, d, dec, xtor, body) ->
          FTm.Unfold (xi_vars, d, dec, xtor, go body)
      | FTm.Take (p, v, ty, body) -> FTm.Take (p, v, ty, go body)
      | FTm.Put (p, v, ty, body) -> FTm.Put (p, v, ty, go body)
      | FTm.Join _ -> failwith "Linearize: a join that is not lifted"
      | FTm.Invoke _ | FTm.Jump _ | FTm.Axiom _ | FTm.AxiomDest _
      | FTm.Ret _ | FTm.End -> cmd

let linearize_def (fdef: FTm.definition) : ATm.definition =
  let var_types = List.fold_left (fun tbl (v, ct) ->
    Common.Identifiers.Ident.add v ct tbl
  ) Common.Identifiers.Ident.emptytbl fdef.term_params in
  let st = mk_state var_types in
  let ctx_vars = List.map fst fdef.term_params in
  let body' =
    linearize_cmd st ctx_vars VarMap.empty (box_holes VarMap.empty fdef.body) in
  { ATm.path = fdef.path
  ; term_params = List.map (fun (v, ct) -> (v, convert_chiral ct)) fdef.term_params
  ; body = body'
  }