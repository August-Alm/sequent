(**
  module: Modules.Syntax
  description: Structures, signatures and functors over any base language.

  After modules.ml of "A modular module system", copyright 1999 Xavier
  Leroy, distributed under the GNU General Public Licence.
*)

open Common.Identifiers

exception Error = Common.Diagnostic.Error

let error ?(code = "E0500") (message: string) =
  Common.Diagnostic.fail ~code message

(* Values, types and modules of the same name do not clash *)
type namespace = Values | Types | Modules

let describe = function
    Values -> "value" | Types -> "type" | Modules -> "module"

(* What the base language is *)
module type CORE_SYNTAX = sig
  (* A definition as written, and as its checker returns it *)
  type term
  type typed_term
  (* What a definition declares *)
  type val_type
  (* The definition of a manifest type *)
  type def_type
  (* What is known of a type without its definition *)
  type kind
  val subst_valtype: Path.subst -> val_type -> val_type
  val subst_deftype: Path.subst -> def_type -> def_type
  val subst_kind: Path.subst -> kind -> kind
end

module type MOD_SYNTAX = sig
  module Core: CORE_SYNTAX

  (* A type is abstract or manifest *)
  type type_decl = { kind: Core.kind; manifest: Core.def_type option }

  type mod_type =
    (* sig ... end *)
      Signature of signature
    (* functor (X: mty) -> mty *)
    | Functor_type of Ident.t * mod_type * mod_type

  and signature = specification list

  and specification =
      Value_sig of Ident.t * Core.val_type
    | Type_sig of Ident.t * type_decl
    | Module_sig of Ident.t * mod_type

  (* 'tm is the type of a definition: Core.term or Core.typed_term *)
  type 'tm mod_term =
    (* X or X.Y.Z *)
      Longident of Path.t
    (* struct ... end *)
    | Structure of 'tm structure
    (* functor (X: mty) => m *)
    | Functor of Ident.t * mod_type * 'tm mod_term
    (* m1(m2) *)
    | Apply of 'tm mod_term * 'tm mod_term
    (* (m : mty) *)
    | Constraint of 'tm mod_term * mod_type

  and 'tm structure = 'tm definition list

  and 'tm definition =
      Value_str of Ident.t * 'tm
    | Type_str of Ident.t * type_decl
    | Module_str of Ident.t * 'tm mod_term

  val spec_ident: specification -> Ident.t
  val spec_namespace: specification -> namespace
  val def_ident: 'tm definition -> Ident.t
  val subst_typedecl: Path.subst -> type_decl -> type_decl
  val subst_modtype: Path.subst -> mod_type -> mod_type
  val subst_spec: Path.subst -> specification -> specification
end

module Mod_syntax (Core_syntax: CORE_SYNTAX) = struct
  module Core = Core_syntax

  type type_decl = { kind: Core.kind; manifest: Core.def_type option }

  type mod_type =
      Signature of signature
    | Functor_type of Ident.t * mod_type * mod_type

  and signature = specification list

  and specification =
      Value_sig of Ident.t * Core.val_type
    | Type_sig of Ident.t * type_decl
    | Module_sig of Ident.t * mod_type

  type 'tm mod_term =
      Longident of Path.t
    | Structure of 'tm structure
    | Functor of Ident.t * mod_type * 'tm mod_term
    | Apply of 'tm mod_term * 'tm mod_term
    | Constraint of 'tm mod_term * mod_type

  and 'tm structure = 'tm definition list

  and 'tm definition =
      Value_str of Ident.t * 'tm
    | Type_str of Ident.t * type_decl
    | Module_str of Ident.t * 'tm mod_term

  let spec_ident = function
      Value_sig (id, _) | Type_sig (id, _) | Module_sig (id, _) -> id

  let spec_namespace = function
      Value_sig _ -> Values | Type_sig _ -> Types | Module_sig _ -> Modules

  let def_ident = function
      Value_str (id, _) | Type_str (id, _) | Module_str (id, _) -> id

  let subst_typedecl (sub: Path.subst) (decl: type_decl) : type_decl =
    { kind = Core.subst_kind sub decl.kind
    ; manifest = Option.map (Core.subst_deftype sub) decl.manifest
    }

  let rec subst_modtype (sub: Path.subst) (mty: mod_type) : mod_type =
    match mty with
      Signature sg -> Signature (List.map (subst_spec sub) sg)
    | Functor_type (id, arg, res) ->
        Functor_type (id, subst_modtype sub arg, subst_modtype sub res)

  and subst_spec (sub: Path.subst) (item: specification) : specification =
    match item with
      Value_sig (id, vty) -> Value_sig (id, Core.subst_valtype sub vty)
    | Type_sig (id, decl) -> Type_sig (id, subst_typedecl sub decl)
    | Module_sig (id, mty) -> Module_sig (id, subst_modtype sub mty)
end
