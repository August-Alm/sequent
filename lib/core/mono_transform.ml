(**
  module: Core.Mono_transform
  description: Term and command transformation for monomorphization.
  
  This module handles the actual transformation of terms, commands, and
  definitions during monomorphization. It transforms polymorphic constructs
  into monomorphic equivalents using the codata types generated during analysis.
*)

open Common.Identifiers
open Common.Types
open Types.CoreTypes
open Mono_types

module T = Terms

(* ========================================================================= *)
(* Transformation Context                                                    *)
(* ========================================================================= *)

(** Context for transformation *)
type transform_ctx =
  { mono_infos: mono_info Path.tbl
  ; types_ctx: context  (* Type context for checking inhabitable kinds *)
  ; dtor_flows: Mono_spec.ground_arg list Path.tbl  (* dtor_path -> instantiations *)
  ; forall_bound: Ident.t list  (* Type vars bound by enclosing NewForall *)
  ; forall_insts: (Mono_spec.ground_arg * Mono_spec.ground_arg list) list  (* ∀ type -> the types it is instantiated at *)
  ; for_decs: (Mono_spec.ground_arg * dec) list ref  (* ∀ type -> its For-codata, generated on demand *)
  ; xtor_insts: instantiation list Path.tbl  (* constructor -> instantiations of its hidden type parameters *)
  }

(* ========================================================================= *)
(* Helper Functions                                                          *)
(* ========================================================================= *)

(** Check if a type uses any of the given type variables *)
let rec typ_uses_vars (vars: Ident.t list) (ty: typ): bool =
  match ty with
    TVar v -> List.mem v vars
  | _ -> List.exists (typ_uses_vars vars) (parts ty)

(** Check if a type contains a free type variable (TVar); the variable of a
    ∀ type inside it does not count *)
let typ_has_tvar (ty: typ): bool =
  let rec go bound ty =
    match ty with
      TVar v -> not (List.exists (Ident.equal v) bound)
    | Forall (v, k, b) -> go bound k || go (v :: bound) b
    | _ -> List.exists (go bound) (parts ty)
  in
  go [] ty

(** Try to find an InstantiateDtor type within a Match on raise.
    Pattern: Match(raise_dec, [raise.thunk(u) => Cut(Var u, InstantiateDtor(T))])
    Returns Some T if the pattern matches, None otherwise. *)
let find_instantiate_in_raise_match (consumer: T.term): (typ * Ident.t) option =
  match consumer with
    T.Match (_dec, [(xtor, [], [u], cmd)]) ->
      (* Check if this is a match on raise.thunk *)
      if Path.equal xtor Prim.thunk_sym then
        (* Look for Cut(Var u, InstantiateDtor T) in the command *)
        (match cmd with
          T.Cut (_, T.Var v, T.InstantiateDtor inst_typ) 
          when Ident.equal v u -> Some (inst_typ, u)
        | _ -> None)
      else None
  | _ -> None

(* ========================================================================= *)
(* Forall Types                                                              *)
(* ========================================================================= *)

(** The types a ∀ type is instantiated at *)
let forall_instantiations (ctx: transform_ctx) (forall_typ: typ)
    : Mono_spec.ground_arg list =
  match List.assoc_opt (typ_to_ground_arg forall_typ) ctx.forall_insts with
    Some insts -> insts
  | None -> []

(** The For-codata of the type ∀a:k. body: one destructor per type it is
    instantiated at, taking the continuation for the instantiated body *)
let rec for_dec (ctx: transform_ctx) (a: Ident.t) (k: typ) (body: typ): dec =
  let forall_typ = Forall (a, k, body) in
  let key = typ_to_ground_arg forall_typ in
  match List.assoc_opt key !(ctx.for_decs) with
    Some dec -> dec
  | None ->
      let name = fresh_inline_for_name () in
      let dec =
        { name
        ; data_sort = Codata
        ; usage = Unr
        ; param_kinds = []
        ; type_args = []
        ; xtors = []
        } in
      (* Registered before its destructors: their types can mention it *)
      ctx.for_decs := (key, dec) :: !(ctx.for_decs);
      let xtors = List.mapi (fun idx inst ->
        let (index, inst_typs) = open_instantiation ctx.types_ctx [inst] in
        let subst = Ident.add a (List.hd inst_typs) Ident.emptytbl in
        { name = dtor_name_for_inst name idx
        ; quantified = index
        ; existentials = []
        ; argument_types = [cns (translate_typ ctx (apply_fresh_subst subst body))]
        ; main = Sgn (name, [])
        ; original_index = idx
        }
      ) (forall_instantiations ctx forall_typ) in
      let dec = { dec with xtors } in
      ctx.for_decs := (key, dec) :: List.remove_assoc key !(ctx.for_decs);
      dec

(** Replace every ∀ type in a type by its For-codata *)
and translate_typ (ctx: transform_ctx) (ty: typ): typ =
  match ty with
    Forall (a, k, body) -> Sgn ((for_dec ctx a k body).name, [])
  | _ -> map_parts (translate_typ ctx) ty

(** As translate_typ with the For-codata that there are, for a type that
    may mention some already: Focus instantiates declarations itself. A ∀
    type that no term has stays. *)
let translate_known (for_decs: (Mono_spec.ground_arg * dec) list)
    : typ -> typ =
  let original (name: Path.t) = List.find_map (fun (key, (dec: dec)) ->
    if Path.equal dec.name name then Some (ground_arg_to_typ key) else None
  ) for_decs in
  let rec plain ty =
    match ty with
      Sgn (name, []) -> Option.value (original name) ~default:ty
    | _ -> map_parts plain ty in
  let rec go ty =
    match ty with
      Forall _ ->
        (* An unknown is of a data kind: such a type is not looked up *)
        (match List.assoc_opt (typ_to_ground_arg (plain ty)) for_decs with
          Some dec -> Sgn (dec.name, [])
        | None -> ty
        | exception Failure _ -> ty)
    | _ -> map_parts go ty in
  go

(* ========================================================================= *)
(* Hidden Type Parameters                                                    *)
(* ========================================================================= *)

(** The instantiations of the hidden type parameters of a constructor *)
let xtor_instantiations (ctx: transform_ctx) (dec_name: Path.t) (xtor_name: Path.t)
    : instantiation list =
  match Path.find_opt (Mono_spec.xtor_path dec_name xtor_name) ctx.xtor_insts with
    Some insts -> insts
  | None -> []

(** The variants of a constructor with hidden type parameters: one per
    instantiation, with the parameters replaced. The constructor is the
    declared one, or an instantiated one whose existentials are named like
    the parameters. *)
let xtor_variants (ctx: transform_ctx) (dec_name: Path.t) (x: xtor): xtor list =
  match Mono_spec.hidden_params ctx.types_ctx dec_name x.name with
    [] -> [x]
  | hidden ->
      let is_hidden (v, _) =
        List.exists (fun (_, h) -> Ident.name h = Ident.name v) hidden in
      List.mapi (fun idx inst ->
        let subst = List.fold_left2 (fun subst (_, h) arg ->
          List.fold_left (fun subst (v, _) ->
            if Ident.name v = Ident.name h
            then Ident.add v (ground_arg_to_typ arg) subst else subst
          ) subst (x.quantified @ x.existentials)
        ) Ident.emptytbl hidden inst in
        { x with
          name = dtor_name_for_inst x.name idx
        ; quantified = List.filter (fun p -> not (is_hidden p)) x.quantified
        ; existentials = List.filter (fun p -> not (is_hidden p)) x.existentials
        ; argument_types = List.map (apply_subst_chiral subst) x.argument_types
        ; main = apply_fresh_subst subst x.main
        }
      ) (xtor_instantiations ctx dec_name x.name)

(** A declaration with every constructor that has hidden type parameters
    replaced by its variants. Tags follow the declared order of the variants. *)
let specialize_dec (ctx: transform_ctx) (dec: dec): dec =
  let variants (x: xtor) = xtor_variants ctx dec.name x in
  let has_hidden (x: xtor) =
    Mono_spec.hidden_params ctx.types_ctx dec.name x.name <> [] in
  match Path.find_opt dec.name ctx.types_ctx.decs with
    Some declared when List.exists has_hidden declared.xtors ->
      let names = List.concat_map variants declared.xtors
        |> List.map (fun (x: xtor) -> x.name) in
      let tag (x: xtor) =
        match List.find_index (Path.equal x.name) names with
          Some idx -> idx | None -> x.original_index in
      { dec with xtors = List.concat_map variants dec.xtors
          |> List.map (fun (x: xtor) -> { x with original_index = tag x }) }
  | _ -> dec

(** The declaration as it is after monomorphization *)
let translate_dec (ctx: transform_ctx) (dec: dec): dec =
  let dec = specialize_dec ctx dec in
  { dec with
    type_args = List.map (translate_typ ctx) dec.type_args
  ; xtors = List.map (fun (x: xtor) ->
      { x with
        argument_types = List.map (chiral_map (translate_typ ctx)) x.argument_types
      ; main = translate_typ ctx x.main
      }) dec.xtors
  }

(* ========================================================================= *)
(* Term and Command Transformation                                           *)
(* ========================================================================= *)

(** Transform a term, handling call sites to monomorphized definitions *)
let rec transform_term (ctx: transform_ctx) (tm: T.term): T.term mono_check =
  match tm with
    T.Var _ | T.Lit _ -> Ok tm
  | T.Ctor (dec, xtor, ty_args, args) ->
      let* args' = traverse_result (List.map (transform_term ctx) args) in
      let* xtor' =
        if Mono_spec.hidden_params ctx.types_ctx dec.name xtor = [] then Ok xtor
        else
          (* The variant for the types of the hidden parameters *)
          let inst = List.map typ_to_ground_arg
            (Mono_spec.hidden_args ctx.types_ctx dec.name xtor ty_args) in
          match List.find_index (fun i -> i = inst)
            (xtor_instantiations ctx dec.name xtor) with
            Some idx -> Ok (dtor_name_for_inst xtor idx)
          | None ->
              Error (NoMatchingInstantiation { def_path = xtor; instantiation = inst })
      in
      Ok (T.Ctor (translate_dec ctx dec, xtor', [], args'))
  | T.Dtor (dec, xtor, exist_tys, args) ->
      let* args' = traverse_result (List.map (transform_term ctx) args) in
      let (hidden, others) =
        Mono_spec.own_args ctx.types_ctx dec.name xtor exist_tys in
      let* xtor' =
        if Mono_spec.hidden_params ctx.types_ctx dec.name xtor = [] then Ok xtor
        else
          (* The variant for the types of its own type parameters *)
          let inst = List.map typ_to_ground_arg hidden in
          match List.find_index (fun i -> i = inst)
            (xtor_instantiations ctx dec.name xtor) with
            Some idx -> Ok (dtor_name_for_inst xtor idx)
          | None ->
              Error (NoMatchingInstantiation { def_path = xtor; instantiation = inst })
      in
      Ok (T.Dtor (translate_dec ctx dec, xtor',
        List.map (translate_typ ctx) others, args'))
  | T.Match (dec, branches) ->
      let* branches' =
        traverse_result (List.concat_map (transform_branch ctx dec) branches) in
      Ok (T.Match (translate_dec ctx dec, branches'))
  | T.Comatch (dec, branches) ->
      (* A destructor with type parameters of its own gets one branch per
        variant, as a constructor with hidden ones. For any other one the
        existential type variables are replaced by what the solved flow
        constraints give for the destructor. *)
      let* branches' = traverse_result (List.concat_map (fun ((xtor, _, _, _) as branch) ->
        if Mono_spec.hidden_params ctx.types_ctx dec.name xtor = []
        then [transform_comatch_branch ctx dec branch]
        else transform_branch ctx dec branch) branches) in
      Ok (T.Comatch (translate_dec ctx dec, branches'))
  | T.MuPrd (typ, var, cmd) ->
      let instantiation = match cmd with
          T.Cut ((Sgn (_, [Forall (a, k, body)]) as cut_typ), f,
              (T.Match (raise_dec, _) as consumer)) ->
            Option.map (fun (inst_typ, g) ->
              (a, k, body, cut_typ, f, raise_dec, inst_typ, g)
            ) (find_instantiate_in_raise_match consumer)
        | _ -> None
      in
      (match instantiation with
        Some (a, k, body, cut_typ, f, raise_dec, inst_typ, g) ->
          (* f{T}: μvar.⟨f | match { thunk(g) ⇒ ⟨g | instantiate{T}⟩ }⟩
            becomes  μvar.⟨f | match { thunk(g) ⇒ ⟨g | inst_T(var)⟩ }⟩ *)
          let for_codata = for_dec ctx a k body in
          let for_typ = Sgn (for_codata.name, []) in
          let inst = typ_to_ground_arg inst_typ in
          let insts = forall_instantiations ctx (Forall (a, k, body)) in
          (match List.find_index (fun i -> [i] = canonical ctx.types_ctx [inst]) insts with
            Some idx ->
              let* f' = transform_term ctx f in
              let index_args = List.map (fun (v, _) -> TVar v)
                (index_vars ctx.types_ctx [inst]) in
              let dtor = T.Dtor (for_codata,
                dtor_name_for_inst for_codata.name idx, index_args, [T.Var var]) in
              Ok (T.MuPrd (translate_typ ctx typ, var,
                T.Cut (translate_typ ctx cut_typ, f',
                  T.Match (translate_dec ctx raise_dec,
                    [(Prim.thunk_sym, [], [g],
                      T.Cut (for_typ, T.Var g, dtor))]))))
          | None ->
              Error (NoMatchingInstantiation
                { def_path = for_codata.name; instantiation = [inst] }))
      | None ->
          let* cmd' = transform_command ctx cmd in
          Ok (T.MuPrd (translate_typ ctx typ, var, cmd')))
  | T.MuCns (typ, var, cmd) ->
      let* cmd' = transform_command ctx cmd in
      Ok (T.MuCns (translate_typ ctx typ, var, cmd'))
  | T.NewForall (tvar, kind, body_typ, cont, cmd) ->
      (* One branch per type the ∀ type is instantiated at:
        NewForall(a, k, body_typ, cont, cmd)
        becomes:
        Comatch(For, [ inst_0(cont) => cmd[a:=T0], inst_1(cont) => cmd[a:=T1], ... ])
      *)
      let for_codata = for_dec ctx tvar kind body_typ in
      let* branches = traverse_result (List.mapi (fun idx inst ->
        let (index, inst_typs) = open_instantiation ctx.types_ctx [inst] in
        let subst = Ident.add tvar (List.hd inst_typs) Ident.emptytbl in
        let* cmd' = transform_command ctx (subst_command subst cmd) in
        Ok (dtor_name_for_inst for_codata.name idx, List.map fst index, [cont], cmd')
      ) (forall_instantiations ctx (Forall (tvar, kind, body_typ)))) in
      Ok (T.Comatch (for_codata, branches))

  | T.InstantiateDtor typ ->
      (* An instantiation f{T} is handled as a whole, at its MuPrd *)
      Ok (T.InstantiateDtor typ)

(** Transform a branch of a Match, or of a Comatch for a destructor with
    type parameters of its own. A constructor or destructor with hidden
    type parameters gets one branch per variant, in which the type
    variables that bind the parameters are replaced. *)
and transform_branch
    (ctx: transform_ctx) (dec: dec) ((xtor, tvars, tmvars, cmd): T.branch)
    : T.branch mono_check list =
  if Mono_spec.hidden_params ctx.types_ctx dec.name xtor = [] then
    [ let* cmd' = transform_command ctx cmd in
      Ok (xtor, tvars, tmvars, cmd') ]
  else
    let hidden = Mono_spec.hidden_tyvars ctx.types_ctx dec xtor tvars in
    let tvars' = List.filter (fun v -> not (List.mem_assoc v hidden)) tvars in
    List.mapi (fun idx inst ->
      let subst = List.fold_left (fun subst (tvar, i) ->
        Ident.add tvar (ground_arg_to_typ (List.nth inst i)) subst
      ) Ident.emptytbl hidden in
      let* cmd' = transform_command ctx (subst_command subst cmd) in
      Ok (dtor_name_for_inst xtor idx, tvars', tmvars, cmd')
    ) (xtor_instantiations ctx dec.name xtor)

(** Transform a comatch branch, substituting existential type variables *)
and transform_comatch_branch
    (ctx: transform_ctx) (dec: dec) ((xtor, tvars, tmvars, cmd): T.branch): T.branch mono_check =
  (* Build the destructor path to look up flow instantiations *)
  let dtor_path = Path.access dec.name (Path.basename xtor) in
  
  (* Look up what types should be substituted for this destructor's existentials *)
  let subst = match Path.find_opt dtor_path ctx.dtor_flows with
      Some ground_args when List.length ground_args = List.length tvars ->
        (* Build substitution: tvars[i] -> ground_args[i] *)
        List.fold_left2 (fun s tv garg ->
          Ident.add tv (ground_arg_to_typ garg) s
        ) Ident.emptytbl tvars ground_args
    | _ ->
        (* No flow found, or mismatched arity - no substitution *)
        Ident.emptytbl
  in
  
  (* Apply substitution to the command - this propagates concrete types into the body *)
  let cmd_subst = subst_command subst cmd in
  let* cmd' = transform_command ctx cmd_subst in
  
  (* Keep the type vars to match the xtor's expected arity.
    The type vars are still "bound" but their uses in the body have been substituted. *)
  Ok (xtor, tvars, tmvars, cmd')

(** Transform a command, replacing calls to polymorphic definitions *)
and transform_command (ctx: transform_ctx) (cmd: T.command): T.command mono_check =
  match cmd with
    T.Cut (typ, producer, consumer) ->
      let* producer' = transform_term ctx producer in
      let* consumer' = transform_term ctx consumer in
      Ok (T.Cut (translate_typ ctx typ, producer', consumer'))
  
  | T.Call (def_path, type_args, term_args) ->
      (* Check if the called definition was monomorphized *)
      (match Path.find_opt def_path ctx.mono_infos with
        None ->
          (* Not monomorphized, keep as-is but transform args *)
          let* term_args' = traverse_result (List.map (transform_term ctx) term_args) in
          Ok (T.Call (def_path, type_args, term_args'))
      
      | Some info ->
          (* Separate type args into inhabitable-kind (need concrete types for monomorphization)
            and data-kind (pass through as existentials, TVars are OK) *)
          let paired = List.combine type_args info.type_params in
          let inhabitable_type_args = List.filter_map (fun (ty_arg, (_var, kind)) ->
            if Mono_spec.is_inhabitable_kind ctx.types_ctx kind then Some ty_arg else None
          ) paired in
          let data_kind_type_args = List.filter_map (fun (ty_arg, (_var, kind)) ->
            if Mono_spec.is_inhabitable_kind ctx.types_ctx kind then None else Some ty_arg
          ) paired in
          let current_inst = List.map typ_to_ground_arg inhabitable_type_args in
          let known =
            List.mem (canonical ctx.types_ctx current_inst) info.instantiations in
          
          (* Check if any INHABITABLE-kind type argument uses forall-bound type variables
            or has ANY type variable. Data-kind type args with TVars are fine - they
            pass through as existentials on the destructor, and so do the index
            variables of an instantiation that the analysis found. *)
          if not known
             && (List.exists (typ_uses_vars ctx.forall_bound) inhabitable_type_args 
                 || List.exists typ_has_tvar inhabitable_type_args) then begin
            (* Keep call as-is, but transform term arguments *)
            let* term_args' = traverse_result (List.map (transform_term ctx) term_args) in
            Ok (T.Call (def_path, type_args, term_args'))
          end
          else begin
            (* The definition was monomorphized and we have concrete types for inhabitable params!
              Transform: Call(foo, [T, k], args) where T is inhabitable, k is data-kind
              becomes:   Call(foo.mono, [], [Dtor(For, inst_i, [k], args)]) *)
            let* transformed_args = traverse_result (List.map (transform_term ctx) term_args) in
            
            (* Find the matching instantiation index *)
            (match List.find_index (fun i -> i = canonical ctx.types_ctx current_inst)
              info.instantiations with
              None -> 
                Error (NoMatchingInstantiation { def_path; instantiation = current_inst })
            | Some idx ->
                let dtor_path = dtor_name_for_inst info.generated_codata.name idx in
                let index_args = List.map (fun (v, _) -> TVar v)
                  (index_vars ctx.types_ctx current_inst) in
                (* Build: Call(foo.mono, [], [Dtor(For, inst_i, [data_kind_args; index_args], term_args)]) *)
                let dtor = T.Dtor (info.generated_codata, dtor_path,
                  data_kind_type_args @ index_args, transformed_args) in
                Ok (T.Call (info.mono_path, [], [dtor])))
          end)
  
  | T.Binop (op, t1, t2, t3) ->
      let* t1' = transform_term ctx t1 in
      let* t2' = transform_term ctx t2 in
      let* t3' = transform_term ctx t3 in
      Ok (T.Binop (op, t1', t2', t3'))
  
  | T.Unop (op, t1, t2) ->
      let* t1' = transform_term ctx t1 in
      let* t2' = transform_term ctx t2 in
      Ok (T.Unop (op, t1', t2'))
  
  | T.Extern (name, args, k) ->
      let* args' = traverse_result (List.map (transform_term ctx) args) in
      let* k' = transform_term ctx k in
      Ok (T.Extern (name, args', k'))
  
  | T.If (cond, then_cmd, else_cmd) ->
      let* cond' = transform_term ctx cond in
      let* then_cmd' = transform_command ctx then_cmd in
      let* else_cmd' = transform_command ctx else_cmd in
      Ok (T.If (cond', then_cmd', else_cmd'))

  (* Destination primitives *)
  | T.Alloc (v, d, ty, body) ->
      let* body' = transform_command ctx body in
      Ok (T.Alloc (v, d, translate_typ ctx ty, body'))

  | T.Fill (d, v, ty, body) ->
      let* body' = transform_command ctx body in
      Ok (T.Fill (d, v, translate_typ ctx ty, body'))

  | T.Take (p, v, ty, body) ->
      let* body' = transform_command ctx body in
      Ok (T.Take (p, v, translate_typ ctx ty, body'))

  | T.Put (p, v, ty, body) ->
      let* body' = transform_command ctx body in
      Ok (T.Put (p, v, translate_typ ctx ty, body'))

  | T.Unfold (xi_vars, d, dec, xtor, body) ->
      let* body' = transform_command ctx body in
      Ok (T.Unfold (xi_vars, d, translate_dec ctx dec, xtor, body'))
  
  | T.Ret (typ, tm) ->
      let* tm' = transform_term ctx tm in
      Ok (T.Ret (translate_typ ctx typ, tm'))
  
  | T.End -> Ok T.End

(* ========================================================================= *)
(* Definition Transformation                                                 *)
(* ========================================================================= *)

(** Transform a polymorphic definition into a monomorphic one.
    
    Original:
      def foo{a}(x: T[a], k: R[a]) = body
    
    Becomes:
      def foo.mono(u: cns foo.For) =
        ⟨Comatch(foo.For, [
            inst_0(x, k) => body[t0/a]
            inst_1(x, k) => body[t1/a]
            ...
          ]) | u⟩
    
    Note: Only inhabitable-kind type params are monomorphized.
    Data-kind params (like `k: nat`) are kept as type params on foo.mono.
*)
let transform_definition 
    (ctx: transform_ctx)
    (def: T.definition)
    (info: mono_info)
    : T.definition mono_check =
  
  let codata = info.generated_codata in
  let codata_typ = Sgn (codata.name, []) in
  
  (* Filter type params to only inhabitable-kind ones (these get monomorphized) *)
  let inhabitable_type_params = List.filter (fun (_v, kind) ->
    Mono_spec.is_inhabitable_kind ctx.types_ctx kind
  ) def.type_params in
  
  (* Data-kind type params are kept on the mono definition *)
  let data_kind_params = List.filter (fun (_v, kind) ->
    not (Mono_spec.is_inhabitable_kind ctx.types_ctx kind)
  ) def.type_params in
  
  (* Fresh variable for the consumer parameter *)
  let u = Ident.mk "u" in
  
  (* Generate one branch per instantiation *)
  let* branches = traverse_result (List.mapi (fun idx inst ->
    let (index, inst_typs) = open_instantiation ctx.types_ctx inst in
    (* Create substitution: inhabitable type_param_i -> inst_arg_i *)
    let subst = List.fold_left2 (fun acc (tvar, _kind) arg ->
      Ident.add tvar arg acc
    ) Ident.emptytbl inhabitable_type_params inst_typs in
    
    (* The branch binds the original term parameter names *)
    let param_vars = List.map fst def.term_params in
    
    (* Data-kind type vars for this branch (quantified on the dtor) *)
    let data_kind_tvars = List.map fst (data_kind_params @ index) in
    
    (* Specialize the body by applying the type substitution *)
    let specialized_body = subst_command subst def.body in
    
    (* Also transform any nested calls in the specialized body *)
    let* transformed_body = transform_command ctx specialized_body in
    
    (* Branch: (dtor_name, data_kind_tvars, param_vars, transformed_body) *)
    let dtor_path = dtor_name_for_inst codata.name idx in
    Ok (dtor_path, data_kind_tvars, param_vars, transformed_body)
  ) info.instantiations) in
  
  (* Body: ⟨Comatch(For, branches) | u⟩ *)
  let comatch = T.Comatch (codata, branches) in
  let body = T.Cut (codata_typ, comatch, T.Var u) in
  
  Ok { T.path = info.mono_path
     ; type_params = data_kind_params            (* Keep data-kind params *)
     ; term_params = [(u, cns codata_typ)]       (* Single consumer param *)
     ; body = body
     }
