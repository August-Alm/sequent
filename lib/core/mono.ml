(**
  module: Core.Mono
  description: Monomorphization transformation for the Core language.
  
  This module transforms polymorphic definitions into monomorphic ones by:
  1. Analyzing flow constraints to find all type instantiations
  2. For each polymorphic definition, generating a codata type where each
     destructor carries the specialized term parameters
  3. Transforming the polymorphic definition into a monomorphic one that
     takes a single consumer of the codata type
  4. Transforming call sites to use the appropriate destructor
  
  Example transformation:
  
    def id{a}(x: Prd a, k: Cns a) = ⟨x | k⟩
    
    with instantiations [int, bool] becomes:
    
    codata id.For where
      inst_0(x: Prd int, k: Cns int) : id.For
      inst_1(x: Prd bool, k: Cns bool) : id.For
    
    def id.mono(u: Cns id.For) =
      ⟨Comatch(id.For, [
          inst_0(x, k) => ⟨x | k⟩
          inst_1(x, k) => ⟨x | k⟩
        ]) | u⟩
    
    Call site id{int}(42, k) becomes:
      Call(id.mono, [], [Dtor(id.For, inst_0, [42, k])])
  
  Higher-rank polymorphism:
  
    A ∀ type becomes a codata type with one destructor per type it is
    instantiated at; the destructor takes the continuation for the
    instantiated body. All values of one ∀ type share that codata type.
    
    For f: {c} c -> c that is used as f{int} and f{enum}:
    
    codata inline.For0 where
      inst_0(k: Cns raise(fun(enum, enum))) : inline.For0
      inst_1(k: Cns raise(fun(int, int))) : inline.For0
    
    fun{c}(z: c) => z becomes a comatch with one branch per destructor,
    and f{int} becomes ⟨f | inst_1(k)⟩.
  
  Hidden type parameters:
  
    A type parameter of a data constructor that its result type does not
    mention, as in pack: {a} a -> (a -> int) -> some, is chosen where the
    value is built. The constructor gets one variant per type it is built
    at (pack.inst_0, pack.inst_1, ...), and a match gets one branch per
    variant, with the type variable replaced.

    A type parameter of a destructor's own, as in keep: {a} keeper -> a -> a,
    is chosen where the destructor is invoked. It is treated the same way:
    one variant per type the destructor is invoked at, and one branch per
    variant in a comatch.
  
  Data kinds:
  
    A type parameter of a data kind, as k in len{a}{k: nat}, is not
    monomorphized: it stays a type parameter of the destructor. Likewise
    the variables of such kinds in an instantiation: id{vec(int)(k)} uses
    the destructor inst_i: {k: nat} ... of id.For and passes k to it.
*)

open Common.Identifiers
open Types.CoreTypes

(* Re-export types from Mono_types *)
include Mono_types

(* Re-export transform_ctx and transformation functions from Mono_transform *)
type transform_ctx = Mono_transform.transform_ctx

module T = Terms

(* ========================================================================= *)
(* Main Entry Point                                                          *)
(* ========================================================================= *)

(** Monomorphize an execution context *)
let monomorphize (exe: Mono_spec.exe_ctx): mono_result mono_check =
  (* First, run the flow analysis *)
  match Mono_spec.analyze exe with
    Mono_spec.HasGrowingCycle { cycle; within } ->
      Error (GrowingCycle { cycle; within })
  
  | Mono_spec.Solvable flows ->
      (* Flows to definitions and destructors, and the types each ∀ type is
         instantiated at *)
      let path_flows = List.filter_map (fun (flow: Mono_spec.ground_flow) ->
        match flow.dst with
          Mono_spec.At dst -> Some (dst, flow.src)
        | Mono_spec.AtForall _ -> None
      ) flows in
      let forall_insts = List.fold_left (fun acc (flow: Mono_spec.ground_flow) ->
        match flow.dst, flow.src with
          Mono_spec.AtForall forall_typ, [inst] ->
            let inst = List.hd (canonical exe.types [inst]) in
            let insts = Option.value (List.assoc_opt forall_typ acc) ~default:[] in
            (forall_typ, List.sort_uniq compare (inst :: insts))
            :: List.remove_assoc forall_typ acc
        | _ -> acc
      ) [] flows in

      (* Group flows by destination definition *)
      let flows_by_def = 
        List.fold_left (fun acc (dst, src) ->
          let existing = 
            match Path.find_opt dst acc with
              Some lst -> lst | None -> []
          in
          Path.add dst (src :: existing) acc
        ) Path.emptytbl path_flows
      in
      
      (* Generate mono_info for each polymorphic definition that has instantiations *)
      let poly_defs = Path.to_list exe.defs 
        |> List.filter (fun (_path, (def: T.definition)) -> def.type_params <> [])
      in
      let mono_infos = poly_defs
        |> List.filter_map (fun (path, (def: T.definition)) ->
            let instantiations = 
              match Path.find_opt path flows_by_def with
                Some insts ->
                  List.sort_uniq compare (List.map (canonical exe.types) insts)
              | None -> []
            in
            (* Check if this definition has any inhabitable-kind type params *)
            let has_inhabitable_params = List.exists (fun (_v, kind) ->
              Mono_spec.is_inhabitable_kind exe.types kind
            ) def.type_params in
            (* Monomorphize if:
               1. There are actual instantiations from flow analysis, OR
               2. All type params are data-kind only (need trivial monomorphization
                  to produce the For-type wrapper) *)
            let final_instantiations = 
              if instantiations <> [] then instantiations
              else if not has_inhabitable_params then [[]]  (* Single trivial instantiation *)
              else []  (* No instantiations and has inhabitable params - skip *)
            in
            if final_instantiations = [] then None
            else begin
              let (codata, _codata_path) = 
                generate_codata_for_def exe.types def final_instantiations in
              let higher_rank = analyze_higher_rank_params def in
              let info = 
                { original_path = path
                ; type_params = def.type_params
                ; term_params = def.term_params
                ; instantiations = final_instantiations
                ; generated_codata = codata
                ; mono_path = Path.access path "mono"
                ; higher_rank_params = higher_rank
                } in
              Some (path, info)
            end
          )
        |> Path.of_list
      in
      
      (* Helper to group flows by a path predicate, accumulating source types *)
      let group_flows_by pred =
        List.fold_left (fun acc (dst, src) ->
          if pred (Path.name dst) then
            let existing = match Path.find_opt dst acc with
                Some lst -> List.fold_left (fun l g -> if List.mem g l then l else g :: l) lst src
              | None -> src
            in
            Path.add dst existing acc
          else acc
        ) Path.emptytbl path_flows
      in
      
      (* Build dtor_flows: group flows by destructor path (contains '.') *)
      let dtor_flows = group_flows_by (fun s -> String.contains s '.') in
      
      let ctx: Mono_transform.transform_ctx =
        { mono_infos
        ; types_ctx = exe.types
        ; dtor_flows
        ; forall_bound = []
        ; forall_insts
        ; for_decs = ref []
        ; xtor_insts = Path.map_tbl (List.sort_uniq compare) flows_by_def
        } in

      (* The parameter types of a definition can be ∀ types *)
      let mono_infos = Path.map_tbl (fun info ->
        { info with generated_codata =
            Mono_transform.translate_dec ctx info.generated_codata }
      ) mono_infos in
      let ctx = { ctx with mono_infos } in
      let translate_params (def: T.definition) =
        List.map (fun (v, ct) ->
          (v, chiral_map (Mono_transform.translate_typ ctx) ct)
        ) def.term_params
      in

      (* A polymorphic definition that is never instantiated is unreachable *)
      let live_defs = Path.to_list exe.defs |> List.filter (fun (path, (def: T.definition)) ->
        def.type_params = [] || Path.find_opt path mono_infos <> None) in
      
      (* Transform all definitions *)
      let* transformed_defs = traverse_result (live_defs |> List.map (fun (path, def) ->
        match Path.find_opt path mono_infos with
          Some info -> Mono_transform.transform_definition ctx def info
        | None -> 
            (* Non-polymorphic definition: just transform calls *)
            let* body' = Mono_transform.transform_command ctx def.body in
            Ok { def with body = body'; term_params = translate_params def }
      )) in
      
      (* Also transform main (main is typically monomorphic) *)
      let* main_body' = Mono_transform.transform_command ctx exe.main.body in
      let transformed_main = { exe.main with body = main_body' } in
      
      let new_decs = Path.to_list mono_infos
        |> List.map (fun (_, info) -> info.generated_codata) in
      (* A data declaration whose constructors got variants replaces the
         declared one *)
      let specialized_decs = Path.to_list exe.types.decs |> List.filter_map (fun (_, dec) ->
        let dec' = Mono_transform.specialize_dec ctx dec in
        if dec' == dec then None else Some dec') in
      let all_new_decs =
        new_decs @ specialized_decs @ List.map snd !(ctx.for_decs) in
      
      Ok
        { main = transformed_main
        ; definitions = transformed_defs
        ; new_declarations = all_new_decs
        ; mono_infos
        ; translate = Mono_transform.translate_known !(ctx.for_decs)
        }
