(**
  module: Checked
  description: Checked commands - commands annotated with typing contexts.
  
  This module defines an intrinsically-typed representation of AXIL commands
  where each node carries its typing context. This eliminates the error-prone
  manual context threading in the compiler.
  
  The transformation from `command` to `checked_command` is performed after
  type checking, ensuring that context information is correct.
*)

open Common.Identifiers
open Common.External
open Terms
open Types.AxilTypes
open Types.AxilBase

(** Context: ordered list of bindings (head = first to consume) *)
type ctx = (var * chiral_typ) list

(** Checked branch for switch/new *)
type checked_branch =
  { xtor: Path.t
  ; type_vars: var list
  ; args: (var * chiral_typ) list
  ; branch_ctx: ctx
  ; body: checked_command
  }

(** Checked command: command annotated with typing contexts.
    Each constructor carries all context information needed for compilation.
    
    - CLet: let v = xtor(args); body
    - CSwitch: switch v {...}
    - CNew: new k = (captured){...}; body
    - CInvoke: invoke v.xtor(args)
    - CSubstitute: substitute [mapping]; body
    - CJump: jump label(args)
    - CAxiom: <v | k>
    - CLit, CNewInt, CBinop, CUnop, CIf: primitive operations
    - CRet, CEnd: terminals *)
and checked_command =
  (* let v = xtor(args); body 
     Split context: captured = args consumed by constructor, remaining continues to body *)
  | CLet of
      { ctx: ctx                        (* input context *)
      ; v: var                          (* bound variable *)
      ; v_typ: chiral_typ               (* type of v *)
      ; dec: dec
      ; xtor: Path.t
      ; args: (var * chiral_typ) list   (* consumed prefix with types = captured *)
      ; tail_ctx: ctx                   (* ctx after removing args = remaining *)
      ; body: checked_command           (* body in (v,v_typ)::tail_ctx *)
      } 
  (* switch v { branches } *)
  | CSwitch of
      { ctx: ctx                        (* input context, v at head *)
      ; v: var                          (* scrutinee at head *)
      ; v_typ: chiral_typ
      ; dec: dec
      ; tail_ctx: ctx                  (* ctx without v *)
      ; branches: checked_branch list
      }
  (* new k = (captured_ctx){ branches }; body 
    - captured_ctx: vars stored in closure, used by methods
    - remaining_ctx: vars continuing to body with k prepended *)
  | CNew of
      { ctx: ctx                        (* full input context *)
      ; k: var                          (* continuation variable *)
      ; k_typ: chiral_typ               (* type of k *)
      ; dec: dec
      ; captured_ctx: ctx               (* vars captured by closure *)
      ; remaining_ctx: ctx              (* vars continuing to body *)
      ; branches: checked_branch list
      ; body: checked_command           (* body in (k,k_typ)::remaining_ctx *)
      }
  (* invoke v.xtor(args) *)
  | CInvoke of
      { ctx: ctx                        (* input context *)
      ;  v: var                         (* continuation to invoke *)
      ;  v_typ: chiral_typ
      ;  dec: dec
      ;  xtor: Path.t
      ;  args: (var * chiral_typ) list  (* method args *)
      }
  (* substitute [mapping]; body *)
  | CSubstitute of
      { src_ctx: ctx                    (* input context *)
      ;  mapping: (var * var) list      (* v' -> v mapping *)
      ;  tgt_ctx: ctx                   (* output context (reordered) *)
      ;  body: checked_command
      }
  (* jump label(args) *)
  | CJump of
      { ctx: ctx                        (* input context *)
      ; label: Path.t
      ; args: (var * chiral_typ) list
      }
  (* <v | k> : axiom *)
  | CAxiom of
      { ctx: ctx
      ; typ: ext_type
      ; v: var
      ; k: var
      }
  (* <v | k> at dest(T) *)
  | CAxiomDest of
      { ctx: ctx
      ; typ: typ                       (* inner type T of dest(T) *)
      ; v: var
      ; k: var
      }
  (* lit n { v => body } *)
  | CLit of
      { ctx: ctx
      ; n: int64
      ; v: var
      ; body: checked_command         (* body in (v, prd Int) :: ctx *)
      }
  (* new_int k = { param => branch }; cont 
    Split context:
    - captured_ctx: vars stored in closure, used by branch
    - remaining_ctx: vars continuing to cont with k prepended *)
  | CNewInt of
      { ctx: ctx
      ; ty: ext_type                   (* what the continuation takes *)
      ; k: var
      ; param: var
      ; captured_ctx: ctx              (* vars captured by closure *)
      ; remaining_ctx: ctx             (* vars continuing to cont *)
      ; branch_body: checked_command   (* in param :: captured_ctx *)
      ; cont_body: checked_command     (* in k :: remaining_ctx *)
      }
  (* new_dest k = { d => branch }; cont 
     Like CNewInt but for dest(ty) type.
     - captured_ctx: vars stored in closure, used by branch
     - remaining_ctx: vars continuing to cont with k prepended *)
  | CNewDest of
      { ctx: ctx
      ; k: var
      ; d: var                         (* destination parameter *)
      ; ty: typ                        (* inner type T of dest(T) *)
      ; captured_ctx: ctx              (* vars captured by closure *)
      ; remaining_ctx: ctx             (* vars continuing to cont *)
      ; branch_body: checked_command   (* in d :: captured_ctx *)
      ; cont_body: checked_command     (* in k :: remaining_ctx *)
      }
  (* op(x, y) { v => body } *)
  | CBinop of
      { ctx: ctx
      ; op: binop
      ; x: var
      ; y: operand
      ; v: var
      ; body: checked_command          (* in (v, Prd Int)::ctx *)
      }
  (* op(x) { v => body } *)
  | CUnop of
      { ctx: ctx
      ; op: unop
      ; x: var
      ; v: var
      ; body: checked_command          (* in (v, Prd Int)::ctx *)
      }
  (* f(x, ..) { v => body } *)
  | CExtern of
      { ctx: ctx
      ; f: c_function
      ; args: var list
      ; v: var
      ; body: checked_command          (* in (v, Prd result)::ctx *)
      }
  (* if(test) { then; else } *)
  | CIf of
      { ctx: ctx
      ; test: test
      ; then_cmd: checked_command
      ; else_cmd: checked_command
      }
  (* let (v, d) = alloc{ty}; body *)
  | CAlloc of
      { ctx: ctx
      ; v: var
      ; d: var
      ; ty: typ
      ; body: checked_command          (* in (d, Prd dest(ty))::(v, Prd ty)::ctx *)
      }
  (* fill d v; body *)
  | CFill of
      { ctx: ctx                        (* d at head, v second *)
      ; d: var
      ; v: var
      ; ty: typ
      ; tail_ctx: ctx                   (* ctx after consuming d and v *)
      ; body: checked_command           (* in tail_ctx *)
      }
  (* let (xi) = unfold d m; body *)
  | CUnfold of
      { ctx: ctx                        (* d at head *)
      ; xi_vars: (var * chiral_typ) list  (* subdestinations with types *)
      ; d: var
      ; dec: dec
      ; xtor: Path.t
      ; tail_ctx: ctx                   (* ctx after consuming d *)
      ; body: checked_command           (* in xi_vars @ tail_ctx *)
      }
  (* let v = take p; body *)
  | CTake of
      { ctx: ctx                        (* p at head *)
      ; p: var
      ; v: var
      ; ty: typ
      ; body: checked_command           (* in (v, Prd ty)::ctx without p *)
      }
  (* put p v; body *)
  | CPut of
      { ctx: ctx                        (* p at head, v second *)
      ; p: var
      ; v: var
      ; ty: typ
      ; body: checked_command           (* in ctx without p and v *)
      }
  (* ret ty v *)
  | CRet of
      { ctx: ctx
      ; typ: typ
      ; v: var
      }
  (* end *)
  | CEnd of
      { ctx: ctx
      }

(** Checked definition *)
type checked_definition = {
  path: Path.t;
  (** Parameters with types = initial context *)
  params: ctx;
  body: checked_command;
}

(* ========================================================================= *)
(* Context Helpers                                                           *)
(* ========================================================================= *)

(** Extract n elements from head of context *)
let take_ctx (n: int) (ctx: ctx) : ctx =
  let rec aux n acc = function
      _ when n = 0 -> List.rev acc
    | [] -> List.rev acc
    | x :: xs -> aux (n - 1) (x :: acc) xs
  in
  aux n [] ctx

(** Drop n elements from head of context *)
let drop_ctx (n: int) (ctx: ctx) : ctx =
  let rec aux n = function
      lst when n = 0 -> lst
    | [] -> []
    | _ :: xs -> aux (n - 1) xs
  in
  aux n ctx

(** Look up variable in context *)
let lookup_ctx (ctx: ctx) (v: var) : chiral_typ option =
  List.find_map (fun (x, ct) -> if Ident.equal x v then Some ct else None) ctx

(** Look up variable in context (must exist) *)
let lookup_ctx_exn (ctx: ctx) (v: var) : chiral_typ =
  match lookup_ctx ctx v with
    Some ct -> ct
  | None -> failwith ("variable not in context: " ^ Ident.name v)

(** Extract specific variables from context (preserving order) *)
let extract_vars (ctx: ctx) (vars: var list) : ctx =
  List.map (fun v -> (v, lookup_ctx_exn ctx v)) vars

(** Remove a specific variable from context *)
let remove_var (ctx: ctx) (v: var) : ctx =
  List.filter (fun (x, _) -> not (Ident.equal x v)) ctx

(* ========================================================================= *)
(* Transformation from command to checked_command                            *)
(* ========================================================================= *)

(** Transform a command into a checked_command.
    ctx: the typing context at this point (from type checker flow) *)
let rec check_cmd (defs: definition Path.tbl) (ctx: ctx) (cmd: command) 
    : checked_command =
  match cmd with
    Let { v; dec; xtor; captured_ctx; remaining_ctx; body } ->
      (* Find xtor to get argument types - must match what Switch uses *)
      let xtor_info = match List.find_opt (fun (x: xtor) -> 
          Path.equal x.name xtor
        ) dec.xtors
        with
          Some x -> x
        | None -> failwith ("xtor not found in Let: " ^ Path.name xtor)
      in
      (* Use xtor.argument_types for consistency with Switch loading *)
      let args_bindings = List.map2 (fun v ct -> (v, ct)) captured_ctx xtor_info.argument_types in
      let v_typ = prd (Sgn (dec.name, dec.type_args)) in
      (* Compute remaining context for body *)
      let remaining_typed_ctx = List.filter (fun (x, _) ->
        List.exists (fun r -> Common.Identifiers.Ident.equal x r) remaining_ctx
      ) ctx in
      let new_ctx = (v, v_typ) :: remaining_typed_ctx in
      CLet
        { ctx
        ; v
        ; v_typ
        ; dec
        ; xtor = xtor
        ; args = args_bindings
        ; tail_ctx = remaining_typed_ctx
        ; body = check_cmd defs new_ctx body
        }

  | Switch (v, dec, branches) ->
    let v_typ = lookup_ctx_exn ctx v in
      let tail_ctx = drop_ctx 1 ctx in  (* v is at head *)
      let checked_branches = List.map (fun (xtor_name, type_vars, term_vars, body) ->
        check_clause defs dec tail_ctx xtor_name type_vars term_vars body
      ) branches in
      CSwitch
        { ctx
        ; v
        ; v_typ
        ; dec
        ; tail_ctx
        ; branches = checked_branches
        }

  | New { v; dec; captured_ctx; remaining_ctx; branches; body } ->
      let k_typ = cns (Sgn (dec.name, dec.type_args)) in
      (* MOVE SEMANTICS:
        - captured_typed_ctx (bs): goes to closure, used by methods
        - remaining_typed_ctx (as): continues to body with k prepended
        
        IMPORTANT: Preserve ORDER from captured_ctx/remaining_ctx, not from ctx!
        The methods/body were linearized with those specific orderings. *)
      let captured_typed_ctx = List.map (fun c ->
        (c, lookup_ctx_exn ctx c)
      ) captured_ctx in
      let remaining_typed_ctx = List.map (fun r ->
        (r, lookup_ctx_exn ctx r)
      ) remaining_ctx in
      (* Methods run in captured_ctx *)
      let checked_branches = List.map (fun (xtor_name, type_vars, term_vars, inner_body) ->
        check_method defs dec captured_typed_ctx xtor_name type_vars term_vars inner_body
      ) branches in
      (* Body runs in (k, k_typ) :: remaining_ctx *)
      let new_ctx = (v, k_typ) :: remaining_typed_ctx in
      CNew
        { ctx
        ; k = v
        ; k_typ
        ; dec
        ; captured_ctx = captured_typed_ctx
        ; remaining_ctx = remaining_typed_ctx
        ; branches = checked_branches
        ; body = check_cmd defs new_ctx body
        }

  | Invoke (v, dec, xtor_name, args) ->
      (* Find xtor to get argument types - must match what the method expects *)
      let xtor_info = match List.find_opt (fun (x: xtor) -> 
          Path.equal x.name xtor_name
        ) dec.xtors
        with
          Some x -> x
        | None -> failwith ("xtor not found in Invoke: " ^ Path.name xtor_name)
      in
      (* Use xtor.argument_types for consistency with method loading *)
      let args_bindings = List.map2 (fun v ct -> (v, ct)) args xtor_info.argument_types in
      let v_typ = lookup_ctx_exn ctx v in
      CInvoke
        { ctx
        ; v
        ; v_typ
        ; dec
        ; xtor = xtor_name
        ; args = args_bindings
        }

  | Substitute (mapping, body) ->
      let tgt_ctx = List.map (fun (v', v) -> (v', lookup_ctx_exn ctx v)) mapping in
      CSubstitute
        { src_ctx = ctx
        ; mapping
        ; tgt_ctx
        ; body = check_cmd defs tgt_ctx body
        }

  | Jump (label, args) ->
      (* Look up definition to get param types - must match what the definition expects *)
      let def = match Path.find_opt label defs with
          Some d -> d
        | None -> failwith ("definition not found for Jump: " ^ Path.name label)
      in
      (* Use definition's param types for consistency *)
      let args_bindings = List.map2 (fun arg (_, param_typ) -> (arg, param_typ)) 
          args def.term_params in
      CJump { ctx; label; args = args_bindings }

  | Axiom (typ, v, k) ->
      CAxiom { ctx; typ; v; k }

  | AxiomDest (typ, v, k) ->
      CAxiomDest { ctx; typ; v; k }

  | Lit (n, v, body) ->
      let new_ctx = (v, Prd (Ext Int)) :: ctx in
      CLit { ctx; n; v; body = check_cmd defs new_ctx body }

  | NewInt { ty; k; v = param; captured_ctx; remaining_ctx; branch; cont } ->
      (* MOVE SEMANTICS:
        - captured_ctx: vars stored in closure, used by branch
        - remaining_ctx: vars continuing to cont with k prepended
        
        IMPORTANT: Preserve ORDER from captured_ctx/remaining_ctx, not from ctx!
        The branch/cont were linearized with those specific orderings. *)
      let captured_typed_ctx = List.map (fun c ->
        (c, lookup_ctx_exn ctx c)
      ) captured_ctx in
      let remaining_typed_ctx = List.map (fun r ->
        (r, lookup_ctx_exn ctx r)
      ) remaining_ctx in
      let k_ctx = (k, cns (Ext ty)) :: remaining_typed_ctx in
      (* Branch: param at TAIL (like args in CNew methods), captured at HEAD *)
      let param_ctx = captured_typed_ctx @ [(param, Prd (Ext ty))] in
      CNewInt
        { ctx
        ; ty
        ; k
        ; param
        ; captured_ctx = captured_typed_ctx
        ; remaining_ctx = remaining_typed_ctx
        ; branch_body = check_cmd defs param_ctx branch
        ; cont_body = check_cmd defs k_ctx cont
        }

  | NewDest { k; d; ty; captured_ctx; remaining_ctx; branch; cont } ->
      (* Like NewInt but for dest(ty) type *)
      let captured_typed_ctx = List.map (fun c ->
        (c, lookup_ctx_exn ctx c)
      ) captured_ctx in
      let remaining_typed_ctx = List.map (fun r ->
        (r, lookup_ctx_exn ctx r)
      ) remaining_ctx in
      let k_ctx = (k, cns (Dest ty)) :: remaining_typed_ctx in
      (* Branch: d at TAIL (like args in CNew methods), captured at HEAD *)
      let d_ctx = captured_typed_ctx @ [(d, Prd (Dest ty))] in
      CNewDest
        { ctx
        ; k
        ; d
        ; ty
        ; captured_ctx = captured_typed_ctx
        ; remaining_ctx = remaining_typed_ctx
        ; branch_body = check_cmd defs d_ctx branch
        ; cont_body = check_cmd defs k_ctx cont
        }

  | Binop (op, x, y, v, body) ->
      let (_, _, result) = binop_words op in
      let new_ctx = (v, Prd (Ext result)) :: ctx in
      CBinop { ctx; op; x; y; v; body = check_cmd defs new_ctx body }

  | Unop (op, x, v, body) ->
      let new_ctx = (v, Prd (Ext (snd (unop_words op)))) :: ctx in
      CUnop { ctx; op; x; v; body = check_cmd defs new_ctx body }

  | Extern (f, args, v, body) ->
      let new_ctx = (v, Prd (Ext f.result)) :: ctx in
      CExtern { ctx; f; args; v; body = check_cmd defs new_ctx body }

  | If (test, then_cmd, else_cmd) ->
      CIf
        { ctx
        ; test
        ; then_cmd = check_cmd defs ctx then_cmd
        ; else_cmd = check_cmd defs ctx else_cmd
        }

  (* Destination primitives *)

  | Alloc (v, d, ty, body) ->
      let v_typ = Prd ty in
      let d_typ = Prd (Dest ty) in
      (* d at head, v second *)
      let ctx1 = (v, v_typ) :: ctx in
      let ctx2 = (d, d_typ) :: ctx1 in
      CAlloc { ctx; v; d; ty; body = check_cmd defs ctx2 body }

  | Fill (d, v, ty, body) ->
      (* d at head, v second *)
      let tail_ctx = drop_ctx 2 ctx in
      CFill { ctx; d; v; ty; tail_ctx; body = check_cmd defs tail_ctx body }

  | Unfold (xi_vars, d, dec, xtor_name, body) ->
      (* d at head *)
      let tail_ctx = drop_ctx 1 ctx in
      (* Find xtor to get argument types *)
      let xtor = match List.find_opt (fun (x: xtor) ->
          Path.equal x.name xtor_name
        ) dec.xtors
        with
          Some x -> x
        | None -> failwith ("xtor not found in Unfold: " ^ Path.name xtor_name)
      in
      (* Each xi gets type prd[1] dest(τi) *)
      let xi_bindings = List.map2 (fun xi arg_ct ->
        let arg_ty = strip_chirality arg_ct in
        (xi, Prd (Dest arg_ty))
      ) xi_vars xtor.argument_types in
      (* xi's prepended at head of tail_ctx *)
      let new_ctx = xi_bindings @ tail_ctx in
      CUnfold { ctx; xi_vars = xi_bindings; d; dec; xtor = xtor_name; tail_ctx
              ; body = check_cmd defs new_ctx body }

  | Take (p, v, ty, body) ->
      (* p at head *)
      let new_ctx = (v, Prd ty) :: drop_ctx 1 ctx in
      CTake { ctx; p; v; ty; body = check_cmd defs new_ctx body }

  | Put (p, v, ty, body) ->
      (* p at head, v second *)
      CPut { ctx; p; v; ty; body = check_cmd defs (drop_ctx 2 ctx) body }

  | Ret (typ, v) ->
      CRet { ctx; typ; v }

  | End ->
      CEnd { ctx }

(** Check branch for Switch (clause): body runs in args @ tail_ctx *)
and check_clause (defs: definition Path.tbl) (dec: dec) (tail_ctx: ctx)
    (xtor_name: Path.t) (type_vars: var list) (term_vars: var list) 
    (body: command) : checked_branch =
  let xtor = match List.find_opt (fun (x: xtor) -> 
      Path.equal x.name xtor_name
    ) dec.xtors
    with
      Some x -> x
    | None -> failwith ("xtor not found: " ^ Path.name xtor_name)
  in
  let args = List.map2 (fun v ct -> (v, ct)) term_vars xtor.argument_types in
  (* For clauses: args @ tail_ctx *)
  let branch_ctx = args @ tail_ctx in
  { xtor = xtor_name
  ; type_vars
  ; args
  ; branch_ctx
  ; body = check_cmd defs branch_ctx body
  }

(** Check branch for New (method): body runs in args @ captured_ctx *)
and check_method (defs: definition Path.tbl) (dec: dec) (captured_ctx: ctx)
    (xtor_name: Path.t) (type_vars: var list) (term_vars: var list) 
    (body: command) : checked_branch =
  let xtor = match List.find_opt (fun (x: xtor) -> 
      Path.equal x.name xtor_name
    ) dec.xtors
    with
      Some x -> x
    | None -> failwith ("xtor not found: " ^ Path.name xtor_name)
  in
  let args = List.map2 (fun v ct -> (v, ct)) term_vars xtor.argument_types in
  (* Register layout: captured_ctx @ args
     Args are at tail (lower pos_from_end, earlier registers).
     Captured env is at head (higher pos_from_end, later registers).
     This matches: codeMethod as cs -> load as cs where as=captured, cs=args *)
  let branch_ctx = captured_ctx @ args in
  { xtor = xtor_name
  ; type_vars
  ; args
  ; branch_ctx
  ; body = check_cmd defs branch_ctx body
  }

(** Transform a definition *)
let check_definition (defs: definition Path.tbl) (def: definition) 
    : checked_definition =
  let ctx = def.term_params in
  { path = def.path
  ; params = ctx
  ; body = check_cmd defs ctx def.body
  }

(** Transform all definitions *)
let check_definitions (defs: definition Path.tbl) 
    : checked_definition Path.tbl =
  Path.map_tbl (check_definition defs) defs

(* ========================================================================= *)
(* Accessors                                                                 *)
(* ========================================================================= *)

(** Get the input context of a checked_command *)
let get_ctx : checked_command -> ctx = function
    CLet { ctx; _ } -> ctx
  | CSwitch { ctx; _ } -> ctx
  | CNew { ctx; _ } -> ctx
  | CInvoke { ctx; _ } -> ctx
  | CSubstitute { src_ctx; _ } -> src_ctx
  | CJump { ctx; _ } -> ctx
  | CAxiom { ctx; _ } -> ctx
  | CAxiomDest { ctx; _ } -> ctx
  | CLit { ctx; _ } -> ctx
  | CNewInt { ctx; _ } -> ctx
  | CNewDest { ctx; _ } -> ctx
  | CBinop { ctx; _ } -> ctx
  | CUnop { ctx; _ } -> ctx
  | CExtern { ctx; _ } -> ctx
  | CIf { ctx; _ } -> ctx
  | CAlloc { ctx; _ } -> ctx
  | CFill { ctx; _ } -> ctx
  | CUnfold { ctx; _ } -> ctx
  | CTake { ctx; _ } -> ctx
  | CPut { ctx; _ } -> ctx
  | CRet { ctx; _ } -> ctx
  | CEnd { ctx } -> ctx
