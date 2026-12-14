(**
  module: Modules.Typing
  description: The type-checker of the module language.

  After modules.ml of "A modular module system", copyright 1999 Xavier
  Leroy, distributed under the GNU General Public Licence. It differs in
  that definitions declare their types, so that the definitions between two
  modules of a structure form a recursive group, and in that checking returns
  the module with its definitions as the base checker returns them.
*)

open Common.Identifiers
open Syntax

module type ENV = Env.ENV

(* What the checker of the base language supplies *)
module type CORE_TYPING = sig
  module Core: CORE_SYNTAX
  module Env: ENV with module Mod.Core = Core

  (* What the checker makes of an environment. It is made once for all
    that is checked in that environment. *)
  type context
  val context: Env.t -> context

  (* The declared interface of a definition *)
  val valtype_of_term: Core.term -> Core.val_type
  (* Check the definitions of a group, and that what they declare is well
    formed. The environment has the specifications of the whole group. The
    result is in the order of the definitions: each one as the checker
    returns it, or what is wrong with it. *)
  val check_group:
    context -> (Ident.t * Core.term) list ->
    (Ident.t * (Core.typed_term, Common.Diagnostic.t) result) list
  (* Check a value specification of a signature *)
  val check_valtype: context -> Core.val_type -> unit
  val check_kind: context -> Core.kind -> unit
  val kind_deftype: context -> Core.def_type -> Core.kind

  (* Does the first one meet the second, which is the specification? *)
  val valtype_match: Env.t -> Core.val_type -> Core.val_type -> bool
  val kind_match: Env.t -> Core.kind -> Core.kind -> bool
  val deftype_equiv:
    Env.t -> Core.kind -> Core.def_type -> Core.def_type -> bool
  (* The type that a path names, as a manifest type *)
  val deftype_of_path: Path.t -> Core.kind -> Core.def_type
end

module type MOD_TYPING = sig
  module Mod: MOD_SYNTAX
  module Env: ENV with module Mod = Mod

  val type_module:
    ?place:(Ident.t -> Common.Diagnostic.span option) ->
    Env.t -> Mod.Core.term Mod.mod_term ->
    Mod.Core.typed_term Mod.mod_term * Mod.mod_type
  (* place: where the source defines an identifier, for the reports *)
  val type_structure:
    ?place:(Ident.t -> Common.Diagnostic.span option) ->
    Env.t -> Mod.Core.term Mod.structure ->
    Mod.Core.typed_term Mod.structure * Mod.signature
  val check_modtype: Env.t -> Mod.mod_type -> unit
  (* Fails unless a module of the first type can be used at the second *)
  val modtype_match: Env.t -> Mod.mod_type -> Mod.mod_type -> unit
end

module Mod_typing
    (TheMod: MOD_SYNTAX)
    (TheEnv: ENV with module Mod = TheMod)
    (CT: CORE_TYPING with module Core = TheMod.Core and module Env = TheEnv)
= struct
  module Mod = TheMod
  module Env = TheEnv
  open Mod

  type places = Ident.t -> Common.Diagnostic.span option

  (* What is wrong with the component id is reported in it, and at the
    place where it is defined *)
  let about (place: places) (id: Ident.t) (check: unit -> 'a) : 'a =
    try check () with Error reports ->
      raise (Error (List.map (fun report ->
        let report = Common.Diagnostic.within (Ident.name id) report in
        match place id with
          Some span -> Common.Diagnostic.locate span report
        | None -> report
      ) reports))

  (* Matching between module types *)

  let rec modtype_match_in place env mty1 mty2 =
    match mty1, mty2 with
      Signature sig1, Signature sig2 ->
        let (paired, sub) = pair_signature_components sig1 sig2 in
        let ext_env = Env.add_signature sig1 env in
        List.iter (specification_match place ext_env sub) paired
    | Functor_type (param1, arg1, res1), Functor_type (param2, arg2, res2) ->
        let sub = Path.add_subst param1 (Path.of_ident param2) Path.none in
        let res1' = Mod.subst_modtype sub res1 in
        modtype_match_in place env arg2 arg1;
        modtype_match_in place (Env.add_module param2 arg2 env) res1' res2
    | Signature _, Functor_type _ ->
        error ~code:"E0501" "a structure is used where a functor is expected"
    | Functor_type _, Signature _ ->
        error ~code:"E0501" "a functor is used where a structure is expected"

  (* Each component that sig2 specifies with the one of that name in sig1,
    and the identifiers of sig2 as those of sig1 *)
  and pair_signature_components sig1 sig2 =
    List.fold_right (fun item2 (pairs, sub) ->
      let ns = Mod.spec_namespace item2 in
      let name = Ident.name (Mod.spec_ident item2) in
      let matches item1 =
        Mod.spec_namespace item1 = ns
        && Ident.name (Mod.spec_ident item1) = name in
      match List.find_opt matches sig1 with
        Some item1 ->
          let id1 = Mod.spec_ident item1 in
          ((item1, item2) :: pairs,
           Path.add_subst (Mod.spec_ident item2) (Path.of_ident id1) sub)
      | None ->
          error ~code:"E0502"
            ("the " ^ describe ns ^ " " ^ name ^ " is specified, but \
              the structure does not define it")
    ) sig2 ([], Path.none)

  and specification_match place env sub = function
      Value_sig (id, vty1), Value_sig (_, vty2) ->
        if not (CT.valtype_match env vty1 (Core.subst_valtype sub vty2)) then
          about place id (fun () ->
            error ~code:"E0503" ("the value " ^ Ident.name id ^
                   " does not match its specification"))
    | Type_sig (id, decl1), Type_sig (_, decl2) ->
        if not (typedecl_match env id decl1 (Mod.subst_typedecl sub decl2))
        then
          about place id (fun () ->
            error ~code:"E0504" ("the type " ^ Ident.name id ^
                   " does not match its specification"))
    | Module_sig (_, mty1), Module_sig (_, mty2) ->
        modtype_match_in place env mty1 (Mod.subst_modtype sub mty2)
    | _ -> error "components of different sorts are compared"

  and typedecl_match env id decl1 decl2 =
    CT.kind_match env decl1.kind decl2.kind &&
    (match decl1.manifest, decl2.manifest with
      _, None -> true
    | Some typ1, Some typ2 -> CT.deftype_equiv env decl2.kind typ1 typ2
    | None, Some typ2 ->
        CT.deftype_equiv env decl2.kind
          (CT.deftype_of_path (Path.of_ident id) decl1.kind) typ2)

  (* Strengthening: the types of the module at a path are those of that
    path, also where its signature leaves them abstract *)

  let rec strengthen_modtype path mty =
    match mty with
      Signature sg -> Signature (List.map (strengthen_spec path) sg)
    | Functor_type _ -> mty

  and strengthen_spec path item =
    match item with
      Value_sig _ -> item
    | Type_sig (id, decl) ->
        let manifest = match decl.manifest with
            None ->
              Some (CT.deftype_of_path
                (Path.access path (Ident.name id)) decl.kind)
          | Some typ -> Some typ in
        Type_sig (id, { kind = decl.kind; manifest })
    | Module_sig (id, mty) ->
        Module_sig (id,
          strengthen_modtype (Path.access path (Ident.name id)) mty)

  (* Names *)

  (* A structure or signature has one component of a name in each namespace *)
  let declare seen ns id =
    let name = Ident.name id in
    if List.mem (ns, name) seen then
      error ~code:"E0505" ("repeated " ^ describe ns ^ " name " ^ name);
    (ns, name) :: seen

  (* The specifications up to the next module: they may mention each other *)
  let rec split_specs = function
      (Module_sig _ :: _ | []) as rest -> ([], rest)
    | item :: rest ->
        let (group, rest) = split_specs rest in (item :: group, rest)

  let rec split_definitions = function
      (Module_str _ :: _ | []) as rest -> ([], rest)
    | item :: rest ->
        let (group, rest) = split_definitions rest in (item :: group, rest)

  (* Well-formedness of module types *)

  let check_typedecl ctx env id decl =
    CT.check_kind ctx decl.kind;
    match decl.manifest with
      None -> ()
    | Some typ ->
        if not (CT.kind_match env (CT.kind_deftype ctx typ) decl.kind) then
          error ~code:"E0506"
            ("kind mismatch in the definition of type " ^ Ident.name id)

  let rec check_modtype env = function
      Signature sg -> check_signature env [] sg
    | Functor_type (param, arg, res) ->
        check_modtype env arg;
        check_modtype (Env.add_module param arg env) res

  and check_signature env seen sg =
    match sg with
      [] -> ()
    | Module_sig (id, mty) :: rest ->
        let seen = declare seen Modules id in
        check_modtype env mty;
        check_signature (Env.add_module id mty env) seen rest
    | _ ->
        let (group, rest) = split_specs sg in
        let seen = List.fold_left (fun seen item ->
          declare seen (Mod.spec_namespace item) (Mod.spec_ident item)
        ) seen group in
        let env = Env.add_signature group env in
        let ctx = CT.context env in
        List.iter (function
            Value_sig (_, vty) -> CT.check_valtype ctx vty
          | Type_sig (id, decl) -> check_typedecl ctx env id decl
          | Module_sig _ -> ()
        ) group;
        check_signature env seen rest

  (* Typing of module terms. r is what is reported with: a definition that
    its checker rejects goes to failed and is left out of the result. What
    it declares is known, so the rest is checked all the same. *)

  type reporter = { failed: Common.Diagnostic.t list ref; place: places }

  let rec type_module_in r env = function
      Longident path ->
        (Longident path,
         strengthen_modtype path (Env.find_module path env))
    | Structure str ->
        let (str', sg) = type_structure_seen r env [] str in
        (Structure str', Signature sg)
    | Functor (param, mty, body) ->
        check_modtype env mty;
        let (body', res) =
          type_module_in r (Env.add_module param mty env) body in
        (Functor (param, mty, body'), Functor_type (param, mty, res))
    | Apply (funct, (Longident path as arg)) ->
        (match type_module_in r env funct with
          (funct', Functor_type (param, mty_param, mty_res)) ->
            let (_, mty_arg) = type_module_in r env arg in
            modtype_match_in r.place env mty_arg mty_param;
            let sub = Path.add_subst param path Path.none in
            (Apply (funct', Longident path), Mod.subst_modtype sub mty_res)
        | (_, Signature _) ->
            error ~code:"E0507" "a structure is applied to an argument")
    | Apply (_, _) ->
        error ~code:"E0507"
          "a functor can only be applied to the path of a module"
    | Constraint (modl, mty) ->
        check_modtype env mty;
        let (modl', mty') = type_module_in r env modl in
        modtype_match_in r.place env mty' mty;
        (Constraint (modl', mty), mty)

  and type_structure_seen r env seen str =
    match str with
      [] -> ([], [])
    | Module_str (id, modl) :: rest ->
        let (seen, modl', mty) = about r.place id (fun () ->
          let seen = declare seen Modules id in
          let (modl', mty) = type_module_in r env modl in
          (seen, modl', mty)) in
        let (rest', sg) =
          type_structure_seen r (Env.add_module id mty env) seen rest in
        (Module_str (id, modl') :: rest', Module_sig (id, mty) :: sg)
    | _ ->
        let (group, rest) = split_definitions str in
        (* What the group declares is known before anything is checked *)
        let specs = List.filter_map (function
            Value_str (id, term) ->
              Some (Value_sig (id, CT.valtype_of_term term))
          | Type_str (id, decl) -> Some (Type_sig (id, decl))
          | Module_str _ -> None
        ) group in
        let seen = List.fold_left (fun seen item ->
          let id = Mod.spec_ident item in
          about r.place id (fun () ->
            declare seen (Mod.spec_namespace item) id)
        ) seen specs in
        let env = Env.add_signature specs env in
        let ctx = CT.context env in
        List.iter (function
            Type_sig (id, decl) ->
              about r.place id (fun () -> check_typedecl ctx env id decl)
          | Value_sig _ | Module_sig _ -> ()
        ) specs;
        let terms = List.filter_map (function
            Value_str (id, term) -> Some (id, term) | _ -> None
        ) group in
        let checked = CT.check_group ctx terms in
        let group' = List.filter_map (function
            Value_str (id, _) ->
              (match List.find_opt (fun (id', _) -> Ident.equal id id')
                  checked with
                Some (_, Stdlib.Ok typed) -> Some (Value_str (id, typed))
              | Some (_, Stdlib.Error report) ->
                  r.failed := report :: !(r.failed);
                  None
              | None ->
                  error ("the definition " ^ Ident.name id ^ " was not checked"))
          | Type_str (id, decl) -> Some (Type_str (id, decl))
          | Module_str _ -> None
        ) group in
        let (rest', sg) = type_structure_seen r env seen rest in
        (group' @ rest', specs @ sg)

  (* All that is wrong with the definitions is reported, in their order,
    and then what stopped the checking, if something did *)
  let reporting (place: places option) (check: reporter -> 'a) : 'a =
    let r =
      { failed = ref []; place = Option.value place ~default:(fun _ -> None) } in
    match check r with
      result ->
        if !(r.failed) = [] then result
        else raise (Error (List.rev !(r.failed)))
    | exception Error stopped ->
        raise (Error (List.rev !(r.failed) @ stopped))

  let type_module ?place env modl =
    reporting place (fun r -> type_module_in r env modl)

  let type_structure ?place env str =
    reporting place (fun r -> type_structure_seen r env [] str)

  let modtype_match env mty1 mty2 =
    modtype_match_in (fun _ -> None) env mty1 mty2
end
