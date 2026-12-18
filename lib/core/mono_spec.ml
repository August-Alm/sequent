(**
  module: Core.Mono_spec
  description: Type specialization analysis for the Core language.
  
  This module implements flow-based type specialization analysis to determine
  all concrete type instantiations needed for a program, and to detect
  non-terminating (growing) cycles that would cause infinite specialization.
*)

open Common.Identifiers
open Common.External
open Types.CoreTypes

(* ========================================================================= *)
(* Types                                                                     *)
(* ========================================================================= *)

(** Execution context: main function + top-level definitions *)
type exe_ctx = 
  { main: Terms.definition
  ; defs: Terms.definition Path.tbl
  ; types: Types.CoreTypes.context  (* Type context with data_kinds, promoted_ctors *)
  }

(** Monomorphic type argument - represents a type that may contain variables *)
type mono_arg = 
    MonoExt of ext_type                     (* External types like Int *)
  | MonoVar of Path.t * int                 (* Type variable: (definition path, param index) *)
  | MonoSgn of Path.t * mono_arg list       (* Applied type constructor *)
  | MonoApp of mono_arg * mono_arg list     (* Type variable at arguments: built with mono_app *)
  | MonoDest of mono_arg                    (* Destination type *)
  | MonoPromoted of Path.t * Path.t * mono_arg list  (* Promoted constructor *)
  | MonoCall of Path.t * mono_arg list      (* Call of a promoted definition *)
  | MonoRigid of Ident.t                    (* Type variable that is never instantiated *)
  | MonoForall of typ * mono_arg            (* ∀ type: kind of its variable, body *)
  | MonoBound of int                        (* Variable of the n-th enclosing ∀ *)

(** Where instantiations are collected: at a path, or at a ∀ type *)
type 'a target = At of Path.t | AtForall of 'a

(** Flow constraint input *)
type flow_input = 
    Vector of mono_arg list   (* Concrete type arguments *)
  | Forward of mono_arg target  (* Forward all instantiations from another target *)

(** A flow constraint: type arguments flow to a definition's type parameters *)
type flow =
  { input: flow_input
  ; dst: mono_arg target
  }

(* ========================================================================= *)
(* Constraint Generation Monad                                               *)
(* ========================================================================= *)

(** Context for constraint generation *)
type gen_context =
  { defs: Terms.definition Path.tbl           (* All definitions *)
  ; types: Types.CoreTypes.context            (* Type context with data_kinds *)
  ; current_def: Path.t                       (* Current definition being analyzed *)
  ; tparam_map: (Path.t * int) Ident.tbl      (* Type var -> (definition, index) *)
  }

(** Constraint generation monad: context -> (result, flows) *)
type 'a gen = gen_context -> ('a * flow list)

let return (a: 'a): 'a gen = fun _ -> (a, [])

let ( let+ ) (m: 'a gen) (f: 'a -> 'b gen): 'b gen =
  fun ctx ->
    let (a, flows1) = m ctx in
    let (b, flows2) = f a ctx in
    (b, flows1 @ flows2)

let map (f: 'a -> 'b) (m: 'a gen): 'b gen =
  fun ctx -> let (a, flows) = m ctx in (f a, flows)

let emit (flows: flow list): unit gen = fun _ -> ((), flows)

let get_context: gen_context gen = fun ctx -> (ctx, [])

let with_tparams (params: (Ident.t * int) list) (m: 'a gen): 'a gen =
  fun ctx ->
    let tparam_map = List.fold_left (fun tbl (v, i) ->
      Ident.add v (ctx.current_def, i) tbl
    ) ctx.tparam_map params in
    m { ctx with tparam_map }

let with_current_def (path: Path.t) (m: 'a gen): 'a gen =
  fun ctx -> m { ctx with current_def = path }

let sequence (lst: 'a gen list): 'a list gen =
  let rec go acc = function
      [] -> return (List.rev acc)
    | m :: rest -> let+ a = m in go (a :: acc) rest
  in go [] lst

let traverse (lst: 'a list) (f: 'a -> 'b gen): 'b list gen =
  sequence (List.map f lst)

let iter (lst: 'a list) (f: 'a -> unit gen): unit gen =
  traverse lst f |> map (fun _ -> ())

(* ========================================================================= *)
(* Type to mono_arg conversion                                                *)
(* ========================================================================= *)

(** A type at more arguments, as app of the types: once its variable is
    instantiated, the type constructor takes them, and a function on types
    that then has all its arguments is its body at them *)
let rec mono_app (head: mono_arg) (args: mono_arg list): mono_arg =
  match head, args with
    _, [] -> head
  | MonoSgn (name, first), _ ->
      let all = first @ args in
      (match Path.find_opt name !type_functions with
        Some (params, _) when List.length params = List.length all ->
          (* The body at variables, which the arguments then replace *)
          let holes = List.map (fun arg -> (Ident.fresh (), arg)) all in
          let body =
            app (Sgn (name, [])) (List.map (fun (v, _) -> TVar v) holes) in
          fill holes 0 (mono_arg_of_typ Ident.emptytbl body)
      | _ -> MonoSgn (name, all))
  | MonoApp (h, first), _ -> MonoApp (h, first @ args)
  | _ -> MonoApp (head, args)

(** The argument with f applied to the arguments directly inside it, at
    the number of ∀ types they are under *)
and map_mono (f: int -> mono_arg -> mono_arg) (depth: int) (arg: mono_arg)
    : mono_arg =
  match arg with
    MonoExt _ | MonoVar _ | MonoRigid _ | MonoBound _ -> arg
  | MonoSgn (name, targs) -> MonoSgn (name, List.map (f depth) targs)
  | MonoApp (head, targs) -> mono_app (f depth head) (List.map (f depth) targs)
  | MonoDest t -> MonoDest (f depth t)
  | MonoPromoted (data, ctor, targs) ->
      MonoPromoted (data, ctor, List.map (f depth) targs)
  | MonoCall (g, targs) -> MonoCall (g, List.map (f depth) targs)
  | MonoForall (kind, body) -> MonoForall (kind, f (depth + 1) body)

(** Each hole replaced by its argument, whose ∀ variables from outside are
    further out under the ∀ types of the body *)
and fill (holes: (Ident.t * mono_arg) list) (depth: int) (arg: mono_arg)
    : mono_arg =
  let rec lift from arg =
    match arg with
      MonoBound i when i >= from -> MonoBound (i + depth)
    | _ -> map_mono lift from arg in
  match arg with
    MonoRigid v ->
      (match List.find_opt (fun (hole, _) -> Ident.equal hole v) holes with
        Some (_, by) -> if depth = 0 then by else lift 0 by
      | None -> arg)
  | _ -> map_mono (fill holes) depth arg

(** Convert a Core type to a mono_arg, resolving type variables.
    [bound] holds the variables of the enclosing ∀ types, innermost first. *)
and mono_arg_of_typ (tparam_map: (Path.t * int) Ident.tbl) (t: typ): mono_arg =
  let rec convert bound t =
    match t with
      Ext ext -> MonoExt ext
    | TVar v ->
        (match List.find_index (Ident.equal v) bound with
          Some i -> MonoBound i
        | None ->
            match Ident.find_opt v tparam_map with
              Some (def_path, idx) -> MonoVar (def_path, idx)
            | None -> MonoRigid v)
    | TMeta _ ->
        (* Metavariables shouldn't appear in well-typed programs *)
        failwith "Unexpected metavariable in monomorphization"
    | TApp (head, args) ->
        mono_app (convert bound head) (List.map (convert bound) args)
    | Sgn (name, args) ->
        MonoSgn (name, List.map (convert bound) args)
    | Arrow (t1, t2) ->
        (* Function types: encode as a special signature *)
        MonoSgn (Path.of_string "->", [convert bound t1; convert bound t2])
    | Forall (v, k, body) ->
        MonoForall (k, convert (v :: bound) body)
    | Base pol ->
        (* Base polarities - convert to a MonoSgn for type identity *)
        let name = match pol with
            Types.CoreBase.Pos -> "+"
          | Types.CoreBase.Neg -> "-"
        in
        MonoSgn (Path.of_string name, [])
    | PromotedCtor (data_name, ctor_name, args) ->
        MonoPromoted (data_name, ctor_name, List.map (convert bound) args)
    | PromotedFun (f, args) ->
        MonoCall (f, List.map (convert bound) args)
    | Dest t ->
        MonoDest (convert bound t)
  in
  (* Types that are equal by computation get the same instantiation *)
  convert [] (normal_form t)

let typ_to_mono_arg (t: typ): mono_arg gen =
  fun ctx -> (mono_arg_of_typ ctx.tparam_map t, [])

(** Check if a type has a free TVar (not in tparam_map).
    Free TVars indicate GADT existentials that can't be tracked. *)
let typ_has_free_tvar (t: typ): bool gen =
  fun ctx ->
    let rec has_free t =
      match t with
        TVar v -> Ident.find_opt v ctx.tparam_map = None
      | _ -> List.exists has_free (parts t)
    in
    (has_free t, [])

(** Check if a kind is inhabitable (i.e., can have values cut against it).
    Only `type` (Base _) and type constructors (Arrow ending in Base) are inhabitable.
    Data kinds like `nat` (Sgn where name is in data_kinds) are NOT inhabitable. *)
let rec is_inhabitable_kind (types_ctx: Types.CoreTypes.context) (k: typ): bool =
  match k with
    Base _ -> true                        (* type is inhabitable *)
  | Arrow (_, result) -> is_inhabitable_kind types_ctx result  (* T -> type is inhabitable *)
  | Sgn (name, _) ->                      (* Check if this is a data kind *)
      (* If name is in data_kinds table, it's a promoted data type = uninhabitable *)
      Path.find_opt name types_ctx.data_kinds = None
  | PromotedCtor _ -> false               (* promoted constructors are not inhabitable *)
  | _ -> false                            (* conservative: treat unknown as not inhabitable *)

(* ========================================================================= *)
(* Hidden Type Parameters                                                    *)
(* ========================================================================= *)

(** The type parameters of a constructor or a destructor that its result
    type does not determine and that have an inhabitable kind, with their
    position among all its type parameters: what a constructor hides, and
    the type parameters of a destructor's own. They are monomorphized like
    those of a definition. *)
let hidden_params (types: Types.CoreTypes.context) (dec_name: Path.t) (xtor_name: Path.t)
    : (int * Ident.t) list =
  match Path.find_opt dec_name types.decs with
    Some dec ->
      (match List.find_opt (fun (x: xtor) -> Path.equal x.name xtor_name) dec.xtors with
        Some x ->
          List.mapi (fun i (v, kind) -> (i, v, kind)) (x.quantified @ x.existentials)
          |> List.filter_map (fun (i, v, kind) ->
              if not (occurs v x.main) && is_inhabitable_kind types kind
              then Some (i, v) else None)
      | None -> [])
  | None -> []

(** The path that collects the instantiations of the hidden parameters *)
let xtor_path (dec_name: Path.t) (xtor_name: Path.t): Path.t =
  Path.access dec_name (Path.basename xtor_name)

(** Of the type arguments of a constructor, those for its hidden parameters *)
let hidden_args (types: Types.CoreTypes.context) (dec_name: Path.t) (xtor_name: Path.t)
    (ty_args: 'a list): 'a list =
  let hidden = hidden_params types dec_name xtor_name in
  let args = List.filter_map (fun (i, _) -> List.nth_opt ty_args i) hidden in
  if List.length args = List.length hidden then args else []

(** The type arguments of a destructor, which are those for the type
    parameters of its own: the ones for its hidden parameters, and the
    others *)
let own_args (types: Types.CoreTypes.context) (dec_name: Path.t) (xtor_name: Path.t)
    (ty_args: 'a list): 'a list * 'a list =
  let before = match Path.find_opt dec_name types.decs with
      Some dec ->
        (match List.find_opt (fun (x: xtor) -> Path.equal x.name xtor_name) dec.xtors with
          Some x -> List.length x.quantified
        | None -> 0)
    | None -> 0 in
  let hidden = hidden_params types dec_name xtor_name in
  let is_hidden j = List.exists (fun (i, _) -> i - before = j) hidden in
  (List.filteri (fun j _ -> is_hidden j) ty_args,
   List.filteri (fun j _ -> not (is_hidden j)) ty_args)

(** The type variables of a match branch that bind hidden parameters, with the
    index of the parameter among the hidden ones. An instantiated declaration
    names the existentials of a constructor like its type parameters. *)
let hidden_tyvars (types: Types.CoreTypes.context) (dec: dec) (xtor_name: Path.t)
    (tyvars: Ident.t list): (Ident.t * int) list =
  let hidden = hidden_params types dec.name xtor_name in
  match List.find_opt (fun (x: xtor) -> Path.equal x.name xtor_name) dec.xtors with
    Some x when List.length x.existentials = List.length tyvars ->
      List.filter_map (fun (tyvar, (e, _)) ->
        Option.map (fun idx -> (tyvar, idx))
          (List.find_index (fun (_, h) -> Ident.name h = Ident.name e) hidden)
      ) (List.combine tyvars x.existentials)
  | _ -> []

(* ========================================================================= *)
(* Constraint Generation for Terms and Commands                              *)
(* ========================================================================= *)

(** Generate constraints for a type (when it's used) *)
let generate_for_typ (t: typ): unit gen =
  let+ _marg = typ_to_mono_arg t in
  (* Just converting is enough - the constraints come from Call sites *)
  return ()

(** Generate constraints for a term *)
let rec generate_for_term (tm: Terms.term): unit gen =
  match tm with
    Var _ | Lit _ -> return ()
  
  | Ctor (dec, xtor, ty_args, args) ->
      (* Constructor: check if the declaration has type args *)
      let+ () = iter dec.type_args generate_for_typ in
      (* The types of its hidden parameters flow to the constructor *)
      let+ ctx = get_context in
      let+ hidden =
        traverse (hidden_args ctx.types dec.name xtor ty_args) typ_to_mono_arg in
      let+ () =
        if hidden <> [] then
          emit [{ input = Vector hidden; dst = At (xtor_path dec.name xtor) }]
        else
          return ()
      in
      iter args generate_for_term
  
  | Dtor (dec, xtor, exist_tys, args) ->
      (* Process declaration type args *)
      let+ () = iter dec.type_args generate_for_typ in
      
      (* The types of its hidden parameters flow to the destructor, as for
         a constructor. Without hidden parameters all its type arguments
         do: one use of the destructor then gives its branch its types. *)
      let dtor_path = Path.access dec.name (Path.basename xtor) in
      let+ ctx = get_context in
      let flowing =
        if hidden_params ctx.types dec.name xtor = [] then exist_tys
        else fst (own_args ctx.types dec.name xtor exist_tys) in
      let+ mono_args = traverse flowing typ_to_mono_arg in
      let+ () = 
        if List.length mono_args > 0 then
          emit [{ input = Vector mono_args; dst = At dtor_path }]
        else
          return ()
      in
      iter args generate_for_term
  
  | Match (dec, branches) ->
      let+ () = iter dec.type_args generate_for_typ in
      iter branches (generate_for_branch dec)
  
  | Comatch (dec, branches) ->
      let+ () = iter dec.type_args generate_for_typ in
      (* A destructor with hidden parameters is like a constructor with
        them. For any other one, emit a Forward from destructor path to
        current def, and bind branch type vars to the destructor's path so
        destructor existential instantiations flow to the branch. *)
      let+ ctx = get_context in
      iter branches (fun ((xtor, _, _, _) as branch) ->
        if hidden_params ctx.types dec.name xtor = []
        then generate_for_comatch_branch dec branch
        else generate_for_branch dec branch)
  
  | MuPrd (_typ, _var, cmd) ->
      generate_for_command cmd
  
  | MuCns (_typ, _var, cmd) ->
      generate_for_command cmd
  
  | NewForall (var, kind, body_typ, _cont, cmd) ->
      (* The type variable ranges over the types its ∀ type is instantiated at.
        Path.of_ident var collects them. *)
      let forall_path = Path.of_ident var in
      let+ forall_typ = typ_to_mono_arg (Forall (var, kind, body_typ)) in
      let+ () = emit [{ input = Forward (AtForall forall_typ); dst = At forall_path }] in
      fun ctx ->
        let tparam_map = Ident.add var (forall_path, 0) ctx.tparam_map in
        generate_for_command cmd { ctx with tparam_map }
  
  | InstantiateDtor _typ ->
      (* The flow is emitted at the enclosing cut, which has the ∀ type *)
      return ()

(** Generate constraints for a branch (used for Match, and for the branch
    of a Comatch whose destructor has hidden parameters). A type variable
    that binds a hidden parameter ranges over the instantiations of the
    constructor or destructor. *)
and generate_for_branch (dec: dec) ((xtor, tyvars, _tmvars, cmd): Terms.branch): unit gen =
  fun ctx ->
    let tparam_map = List.fold_left (fun tbl (v, idx) ->
      Ident.add v (xtor_path dec.name xtor, idx) tbl
    ) ctx.tparam_map (hidden_tyvars ctx.types dec xtor tyvars) in
    generate_for_command cmd { ctx with tparam_map }

(** Generate constraints for a comatch branch.
    
    This is the key to destructor existential specialization:
    When we have a Comatch like:
      comatch { fold[t](x) => ... }
    and a destructor call like:
      Dtor(fold, [int], ...)
    
    We need the [int] to flow to the branch's type variable t.
    
    We achieve this by:
    1. Binding the branch's type vars to the DESTRUCTOR's path (not the enclosing def)
    2. Emitting a Forward constraint from destructor path to current def
       (so that instantiations propagate transitively)
*)
and generate_for_comatch_branch (dec: dec) ((xtor, tyvars, _tmvars, cmd): Terms.branch): unit gen =
  (* Build the destructor's path: declaration path + destructor name *)
  let dtor_path = Path.access dec.name (Path.basename xtor) in
  
  (* Bind branch type variables to the destructor's path, not the current def.
    This way, when Dtor(fold, [int], ...) emits [int] → fold_path,
    the branch's type var t (bound to fold_path index 0) will get int. *)
  let tparams_indexed = List.mapi (fun i v -> (v, i)) tyvars in
  
  (* Generate body with type vars bound to destructor path *)
  let+ _ctx = get_context in
  fun ctx ->
    let tparam_map = List.fold_left (fun tbl (v, i) ->
      Ident.add v (dtor_path, i) tbl
    ) ctx.tparam_map tparams_indexed in
    let ((), flows) = generate_for_command cmd { ctx with tparam_map } in
    (* Also emit a Forward from destructor path to current def for transitive flow *)
    let forward_flow = { input = Forward (At dtor_path); dst = At ctx.current_def } in
    ((), forward_flow :: flows)

(** Generate constraints for a command *)
and generate_for_command (cmd: Terms.command): unit gen =
  match cmd with
    Cut (typ, producer, consumer) ->
      (* ⟨g | instantiate{T}⟩ instantiates the ∀ type of the cut at T *)
      let+ () =
        (match typ, consumer with
          Forall _, Terms.InstantiateDtor ty_arg ->
            let+ forall_typ = typ_to_mono_arg typ in
            let+ mono_arg = typ_to_mono_arg ty_arg in
            emit [{ input = Vector [mono_arg]; dst = AtForall forall_typ }]
        | _ -> return ())
      in
      let+ () = generate_for_term producer in
      generate_for_term consumer
  
  | Call (def_path, type_args, term_args) ->
      (* This is the key constraint generation site! *)
      (* Emit a flow: the type_args flow to the called definition,
        but ONLY for type params with inhabitable kinds (e.g., `type`).
        Data-kind params (like `k: nat`) don't need monomorphization. *)
      let+ ctx = get_context in
      (* Get the called definition to check parameter kinds *)
      let inhabitable_type_args = 
        match Path.find_opt def_path ctx.defs with
        | Some called_def ->
            (* Pair type_args with their kinds, filter to inhabitable ones *)
            let paired = List.combine type_args called_def.type_params in
            List.filter_map (fun (ty_arg, (_param_var, kind)) ->
              if is_inhabitable_kind ctx.types kind then Some ty_arg else None
            ) paired
        | None -> type_args  (* Conservative: include all if def not found *)
      in
      let+ mono_args = traverse inhabitable_type_args typ_to_mono_arg in
      let+ () = 
        if List.length mono_args > 0 then
          emit [{ input = Vector mono_args; dst = At def_path }]
        else
          return ()
      in
      iter term_args generate_for_term
  
  | Binop (_, t1, t2, t3) ->
      let+ () = generate_for_term t1 in
      let+ () = generate_for_term t2 in
      generate_for_term t3
  
  | Unop (_, t1, t2) ->
      let+ () = generate_for_term t1 in
      generate_for_term t2
  
  | Extern (_, args, k) ->
      let+ () = iter args generate_for_term in
      generate_for_term k
  
  | If (cond, then_cmd, else_cmd) ->
      let+ () = generate_for_term cond in
      let+ () = generate_for_command then_cmd in
      generate_for_command else_cmd

  (* Destination primitives - just recurse into body *)
  | Alloc (_v, _d, _ty, body) ->
      generate_for_command body

  | Fill (_d, _v, _ty, body) ->
      generate_for_command body

  | Take (_p, _v, _ty, body) | Put (_p, _v, _ty, body) ->
      generate_for_command body

  | Unfold (_xi_vars, _d, _dec, _xtor, body) ->
      generate_for_command body
  
  | Ret (_typ, tm) ->
      generate_for_term tm
  
  | End -> return ()

(** Generate constraints for a definition *)
let generate_for_definition (def: Terms.definition): unit gen =
  fun ctx ->
    (* Numbered as in the vectors that calls send: inhabitable kinds only *)
    let tparams_indexed =
      List.filter (fun (_v, k) -> is_inhabitable_kind ctx.types k) def.type_params
      |> List.mapi (fun i (v, _k) -> (v, i)) in
    with_current_def def.path (
      with_tparams tparams_indexed (generate_for_command def.body)) ctx

(* ========================================================================= *)
(* Main entry point for constraint generation                                *)
(* ========================================================================= *)

(** Generate all flow constraints from an execution context, each with the
    definition whose body it comes from *)
let generate_constraints (exe: exe_ctx): (Path.t * flow) list =
  let initial_ctx = 
    { defs = exe.defs
    ; types = exe.types
    ; current_def = exe.main.path
    ; tparam_map = Ident.emptytbl
    }
  in
  let of_definition (def: Terms.definition) =
    let ((), flows) = generate_for_definition def initial_ctx in
    List.map (fun flow -> (def.path, flow)) flows
  in
  (* Main (which should be monomorphic), then all other definitions *)
  of_definition exe.main
  @ List.concat_map (fun (_path, def) -> of_definition def)
      (Path.to_list exe.defs)

(* ========================================================================= *)
(* Cycle detection - Finding growing cycles                                  *)
(* ========================================================================= *)

type index = int
type node = Path.t * index

type edge_type = Growing | Stable
type mono_edge = { edge_src: node; edge_dst: node; edge_type: edge_type }
type forward_edge = { fwd_src: Path.t; fwd_dst: Path.t }

module NodeMap = Map.Make(struct
  type t = node
  let compare (n, i) (m, j) =
    let k = Path.compare n m in
    if k <> 0 then k else Int.compare i j
end)

(** BFS to find a path from start to target *)
let bfs (start: node) (target: node) (graph: node -> node list option): node list option =
  let rec go visited queue =
    match queue with
      [] -> None
    | node :: _ when node = target -> 
        Some (List.rev (target :: visited))
    | (path, idx) :: rest ->
        match graph (path, idx) with
          None -> go visited rest
        | Some neighbors ->
            let unvisited = List.filter (fun (p, i) ->
              not (List.exists (fun (v, j) -> Path.equal v p && i = j) visited)
            ) neighbors in
            go ((path, idx) :: visited) (rest @ unvisited)
  in
  go [] [start]

(** Convert edges to adjacency graph *)
let edges_to_graph (edges: mono_edge list): node list NodeMap.t =
  List.fold_left (fun acc edge ->
    let neighbors = 
      try NodeMap.find edge.edge_src acc 
      with Not_found -> []
    in
    NodeMap.add edge.edge_src (edge.edge_dst :: neighbors) acc
  ) NodeMap.empty edges

(** Convert meta-edges (forwards) to a lookup function *)
let metas_to_fun (metas: forward_edge list): node -> node list option =
  let map: (Path.t, Path.t list) Hashtbl.t = Hashtbl.create (List.length metas) in
  List.iter (fun meta ->
    let neighbors = 
      try Hashtbl.find map meta.fwd_src 
      with Not_found -> []
    in
    Hashtbl.replace map meta.fwd_src (meta.fwd_dst :: neighbors)
  ) metas;
  
  fun (path, index) ->
    match Hashtbl.find_opt map path with
      Some dst_paths -> Some (List.map (fun p -> (p, index)) dst_paths)
    | None -> None

(** Extract edges from a mono argument at top level (stable edges) *)
let rec arg_to_edges (src: mono_arg) (dst: Path.t) (index: index): mono_edge list =
  match src with
    MonoExt _ -> []
  | MonoVar (src_path, src_index) -> 
      [{ edge_src = (src_path, src_index); edge_dst = (dst, index); edge_type = Stable }]
  | MonoSgn (_, targs) -> 
      List.concat_map (fun arg -> inner_arg_to_edges arg dst index) targs
  (* What the variable stands for is a part of the type as well *)
  | MonoApp (head, targs) ->
      List.concat_map (fun arg -> inner_arg_to_edges arg dst index)
        (head :: targs)
  | MonoDest t -> arg_to_edges t dst index
  | MonoPromoted (_, _, targs) | MonoCall (_, targs) ->
      List.concat_map (fun arg -> inner_arg_to_edges arg dst index) targs
  | MonoForall (_, body) -> inner_arg_to_edges body dst index
  | MonoRigid _ | MonoBound _ -> []

(** Extract edges from nested arguments (growing edges) *)
and inner_arg_to_edges (src: mono_arg) (dst: Path.t) (index: index): mono_edge list =
  match src with
    MonoSgn (_, targs) ->
      List.concat_map (fun arg -> inner_arg_to_edges arg dst index) targs
  | MonoApp (head, targs) ->
      List.concat_map (fun arg -> inner_arg_to_edges arg dst index)
        (head :: targs)
  | MonoExt _ -> []
  | MonoVar (src_path, src_index) ->
      [{ edge_src = (src_path, src_index); edge_dst = (dst, index); edge_type = Growing }]
  | MonoDest t -> inner_arg_to_edges t dst index
  | MonoPromoted (_, _, targs) | MonoCall (_, targs) ->
      List.concat_map (fun arg -> inner_arg_to_edges arg dst index) targs
  | MonoForall (_, body) -> inner_arg_to_edges body dst index
  | MonoRigid _ | MonoBound _ -> []

(** A ∀ type with its type variables forgotten *)
let rec forget_vars (arg: mono_arg): mono_arg =
  match arg with
    MonoVar _ -> MonoBound (-1)
  | MonoExt _ | MonoRigid _ | MonoBound _ -> arg
  | MonoSgn (name, targs) -> MonoSgn (name, List.map forget_vars targs)
  | MonoApp (head, targs) ->
      MonoApp (forget_vars head, List.map forget_vars targs)
  | MonoPromoted (data, ctor, targs) ->
      MonoPromoted (data, ctor, List.map forget_vars targs)
  | MonoCall (f, targs) -> MonoCall (f, List.map forget_vars targs)
  | MonoDest t -> MonoDest (forget_vars t)
  | MonoForall (kind, body) -> MonoForall (kind, forget_vars body)

(** Can two such ∀ types have a common instance? *)
let rec overlap (a: mono_arg) (b: mono_arg): bool =
  let all_overlap ts1 ts2 =
    List.length ts1 = List.length ts2 && List.for_all2 overlap ts1 ts2 in
  match a, b with
    MonoBound (-1), _ | _, MonoBound (-1) -> true
  (* A forgotten variable at arguments can be any type at arguments *)
  | MonoApp (MonoBound (-1), _), _ | _, MonoApp (MonoBound (-1), _) -> true
  | MonoApp (h1, ts1), MonoApp (h2, ts2) -> overlap h1 h2 && all_overlap ts1 ts2
  (* A call can compute to anything of its kind *)
  | MonoCall _, _ | _, MonoCall _ -> true
  | MonoSgn (n1, ts1), MonoSgn (n2, ts2) ->
      Path.equal n1 n2 && all_overlap ts1 ts2
  | MonoPromoted (_, c1, ts1), MonoPromoted (_, c2, ts2) ->
      Path.equal c1 c2 && all_overlap ts1 ts2
  | MonoDest t1, MonoDest t2 -> overlap t1 t2
  | MonoForall (k1, b1), MonoForall (k2, b2) -> k1 = k2 && overlap b1 b2
  | _ -> a = b

(** Convert a flow to edges and/or a meta-edge; [node] is the node of a target *)
let flow_to_edges (node: mono_arg target -> Path.t) (flow: flow)
    : mono_edge list option * forward_edge option =
  let dst = node flow.dst in
  match flow.input with
    Vector args ->
      let edges = List.mapi (fun index arg ->
        arg_to_edges arg dst index
      ) args |> List.concat in
      (Some edges, None)
  | Forward src ->
      (None, Some { fwd_src = node src; fwd_dst = dst })

(** Find the smallest growing cycle in the flow constraints, and the
    definition whose body has the instantiation that grows *)
let find_growing_cycle (flows: (Path.t * flow) list)
    : (node list * Path.t) option =
  (* One node per ∀ type, up to its type variables *)
  let forall_typs = List.concat_map (fun ((_, flow): Path.t * flow) ->
    let of_target = function At _ -> [] | AtForall a -> [forget_vars a] in
    (match flow.input with Vector _ -> [] | Forward src -> of_target src)
    @ of_target flow.dst
  ) flows |> List.sort_uniq compare in
  let forall_nodes =
    List.map (fun a -> (a, Path.of_ident (Ident.mk "∀"))) forall_typs in
  let node = function
      At path -> path
    | AtForall a -> List.assoc (forget_vars a) forall_nodes
  in
  let edges_and_metas = List.map (fun (from, flow) ->
    let (edges, meta) = flow_to_edges node flow in
    (Option.map (List.map (fun edge -> (from, edge))) edges, meta)
  ) flows in
  let edges_from = List.concat (List.filter_map fst edges_and_metas) in
  let edges = List.map snd edges_from in
  (* ∀ types with a common instance share its instantiations *)
  let shared = List.concat_map (fun (a, fwd_src) ->
    List.filter_map (fun (b, fwd_dst) ->
      if a <> b && overlap a b then Some { fwd_src; fwd_dst } else None
    ) forall_nodes
  ) forall_nodes in
  let metas = List.filter_map snd edges_and_metas @ shared in
  
  let growing_edges =
    List.filter (fun (_, e) -> e.edge_type = Growing) edges_from in
  
  let graph_map = edges_to_graph edges in
  let meta_fun = metas_to_fun metas in
  
  let full_fun node =
    match NodeMap.find_opt node graph_map with
      Some neighbors -> Some neighbors | None -> meta_fun node
  in
  
  let cycles = List.concat_map (fun (from, edge) ->
    match bfs edge.edge_dst edge.edge_src full_fun with
      Some cycle -> [(cycle, from)] | None -> []
  ) growing_edges in
  
  match cycles with
    [] -> None
  | first :: rest -> Some (List.fold_left (fun best found ->
      if List.length (fst found) < List.length (fst best) then found else best
    ) first rest)

(* ========================================================================= *)
(* Flow solver - Fixpoint computation                                        *)
(* ========================================================================= *)

(** Ground (fully instantiated) type argument *)
type ground_arg =
    GroundExt of ext_type
  | GroundSgn of Path.t * ground_arg list
  | GroundApp of ground_arg * ground_arg list
  | GroundDest of ground_arg
  | GroundPromoted of Path.t * Path.t * ground_arg list
  | GroundCall of Path.t * ground_arg list
  | GroundRigid of Ident.t
  | GroundForall of typ * ground_arg
  | GroundBound of int

(** A ground instantiation: specific type args for a definition *)
type ground_flow = 
  { src: ground_arg list
  ; dst: ground_arg target
  }

(** Get all type variable references in a mono arg *)
let rec get_type_vars (arg: mono_arg): (Path.t * int) list =
  match arg with
    MonoExt _ -> []
  | MonoVar (path, idx) -> [(path, idx)]
  | MonoSgn (_, targs) | MonoPromoted (_, _, targs) | MonoCall (_, targs) ->
      List.concat_map get_type_vars targs
  | MonoApp (head, targs) -> List.concat_map get_type_vars (head :: targs)
  | MonoDest t | MonoForall (_, t) -> get_type_vars t
  | MonoRigid _ | MonoBound _ -> []

(** Convert mono arg to ground arg if possible *)
let rec mono_arg_as_ground (arg: mono_arg): ground_arg option =
  let all_ground targs =
    let gs = List.filter_map mono_arg_as_ground targs in
    if List.length gs = List.length targs then Some gs else None
  in
  match arg with
    MonoExt ext -> Some (GroundExt ext)
  | MonoVar _ -> None
  | MonoDest t ->
      Option.map (fun g -> GroundDest g) (mono_arg_as_ground t)
  | MonoSgn (name, targs) ->
      Option.map (fun gs -> GroundSgn (name, gs)) (all_ground targs)
  | MonoApp (head, targs) ->
      Option.bind (mono_arg_as_ground head) (fun h ->
        Option.map (fun gs -> GroundApp (h, gs)) (all_ground targs))
  | MonoPromoted (data, ctor, targs) ->
      Option.map (fun gs -> GroundPromoted (data, ctor, gs)) (all_ground targs)
  | MonoCall (f, targs) ->
      Option.map (fun gs -> GroundCall (f, gs)) (all_ground targs)
  | MonoRigid v -> Some (GroundRigid v)
  | MonoForall (kind, body) ->
      Option.map (fun g -> GroundForall (kind, g)) (mono_arg_as_ground body)
  | MonoBound i -> Some (GroundBound i)

(** Convert ground arg back to mono arg *)
let rec ground_arg_as_mono (arg: ground_arg): mono_arg =
  match arg with
    GroundExt ext -> MonoExt ext
  | GroundSgn (name, args) -> MonoSgn (name, List.map ground_arg_as_mono args)
  | GroundApp (head, args) ->
      MonoApp (ground_arg_as_mono head, List.map ground_arg_as_mono args)
  | GroundDest t -> MonoDest (ground_arg_as_mono t)
  | GroundPromoted (data, ctor, args) ->
      MonoPromoted (data, ctor, List.map ground_arg_as_mono args)
  | GroundCall (f, args) -> MonoCall (f, List.map ground_arg_as_mono args)
  | GroundRigid v -> MonoRigid v
  | GroundForall (kind, body) -> MonoForall (kind, ground_arg_as_mono body)
  | GroundBound i -> MonoBound i

(** Convert a type to a ground arg, with no type parameters in scope *)
let ground_arg_of_typ (t: typ): ground_arg =
  match mono_arg_as_ground (mono_arg_of_typ Ident.emptytbl t) with
    Some g -> g
  | None -> assert false

(** Convert a target to ground if its ∀ type is ground *)
let ground_target (target: mono_arg target): ground_arg target option =
  match target with
    At path -> Some (At path)
  | AtForall a -> Option.map (fun g -> AtForall g) (mono_arg_as_ground a)

(** Convert a vector flow to a ground flow if all of it is ground *)
let flow_as_ground (flow: flow): ground_flow option =
  match flow.input, ground_target flow.dst with
    Vector args, Some dst ->
      let src = List.filter_map mono_arg_as_ground args in
      if List.length src = List.length args then Some { src; dst } else None
  | _ -> None

(** Partially instantiate a mono arg using a ground flow *)
let rec partially_instantiate (arg: mono_arg) (fact: ground_flow): mono_arg =
  match arg with
    MonoVar (path, index) when fact.dst = At path ->
      (match List.nth_opt fact.src index with
        Some g -> ground_arg_as_mono g
      | None -> arg)
  | _ -> map_mono (fun _ t -> partially_instantiate t fact) 0 arg

(** Instantiate a flow rule using known ground facts *)
let rec instantiate_rule (rule: flow) (facts: ground_flow list): ground_flow list =
  let target_args = function At _ -> [] | AtForall a -> [a] in
  let args =
    (match rule.input with Vector args -> args | Forward src -> target_args src)
    @ target_args rule.dst in
  match List.concat_map get_type_vars args with
    (tvar_path, _) :: _ ->
      (* Instantiate the first type variable, also in the ∀ types *)
      List.concat_map (fun fact ->
        if fact.dst = At tvar_path then
          let inst a = partially_instantiate a fact in
          let on_target = function
              At path -> At path | AtForall a -> AtForall (inst a) in
          let input = match rule.input with
              Vector args -> Vector (List.map inst args)
            | Forward src -> Forward (on_target src) in
          instantiate_rule { input; dst = on_target rule.dst } facts
        else
          []
      ) facts
  | [] ->
      (* Already ground *)
      (match rule.input, ground_target rule.dst with
        Vector _, _ -> Option.to_list (flow_as_ground rule)
      | Forward src, Some dst ->
          (* Forward all facts from src to dst *)
          let src = ground_target src in
          List.filter_map (fun fact ->
            if Some fact.dst = src then Some { fact with dst } else None
          ) facts
      | Forward _, None -> [])

(** One step of fixpoint iteration *)
let solve_step (facts: ground_flow list) (rules: flow list): ground_flow list =
  let more_facts = List.concat_map (fun rule ->
    instantiate_rule rule facts
  ) rules in
  List.fold_left (fun acc fact ->
    if List.mem fact acc then acc else fact :: acc
  ) facts more_facts

(** Fixpoint operator *)
let rec fix_point (f: 'a -> 'a) (x: 'a): 'a =
  let x' = f x in
  if x' = x then x else fix_point f x'

(** Solve flow constraints, returning all ground instantiations *)
let solve (constraints: flow list): ground_flow list =
  let facts = ref [] in
  let rules = ref [] in
  
  List.iter (fun flow ->
    match flow_as_ground flow with
      Some fact -> facts := fact :: !facts
    | None -> rules := flow :: !rules
  ) constraints;
  
  fix_point (fun fs -> solve_step fs !rules) !facts

(* ========================================================================= *)
(* Main analysis interface                                                   *)
(* ========================================================================= *)

(** Result of monomorphization analysis. within is the definition whose
    body has the instantiation that grows. *)
type analysis_result =
    Solvable of ground_flow list
  | HasGrowingCycle of { cycle: node list; within: Path.t }

(** Analyze an execution context for monomorphization *)
let analyze (exe: exe_ctx): analysis_result =
  let constraints = generate_constraints exe in
  match find_growing_cycle constraints with
    Some (cycle, within) -> HasGrowingCycle { cycle; within }
  | None -> Solvable (solve (List.map snd constraints))

(** Check if constraints can be solved (no growing cycles) *)
let can_solve (exe: exe_ctx): bool =
  let constraints = generate_constraints exe in
  match find_growing_cycle constraints with
    Some _ -> false | None -> true
