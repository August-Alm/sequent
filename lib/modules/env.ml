(**
  module: Modules.Env
  description: What the identifiers in scope stand for.

  After modules.ml of "A modular module system", copyright 1999 Xavier
  Leroy, distributed under the GNU General Public Licence.
*)

open Common.Identifiers
open Syntax

module type ENV = sig
  module Mod: MOD_SYNTAX

  type binding =
      Value of Mod.Core.val_type
    | Type of Mod.type_decl
    | Module of Mod.mod_type

  type t
  val empty: t
  val add_value: Ident.t -> Mod.Core.val_type -> t -> t
  val add_type: Ident.t -> Mod.type_decl -> t -> t
  val add_module: Ident.t -> Mod.mod_type -> t -> t
  val add_spec: Mod.specification -> t -> t
  val add_signature: Mod.signature -> t -> t
  val find_value: Path.t -> t -> Mod.Core.val_type
  val find_type: Path.t -> t -> Mod.type_decl
  val find_module: Path.t -> t -> Mod.mod_type
  (* The components of the structure at a path, by name *)
  val find_components: Path.t -> t -> (string * binding) list
  (* Every value and type that a path reaches, in the order of their
    definition. The specification that goes with a path is valid where the
    environment is. *)
  val fold: (Path.t -> binding -> 'a -> 'a) -> t -> 'a -> 'a
end

module Env (Mod_syntax: MOD_SYNTAX) = struct
  module Mod = Mod_syntax

  type binding =
      Value of Mod.Core.val_type
    | Type of Mod.type_decl
    | Module of Mod.mod_type

  type t = binding Ident.tbl

  let empty : t = Ident.emptytbl
  let add_value id vty (env: t) : t = Ident.add id (Value vty) env
  let add_type id decl (env: t) : t = Ident.add id (Type decl) env
  let add_module id mty (env: t) : t = Ident.add id (Module mty) env

  let add_spec (item: Mod.specification) (env: t) : t =
    match item with
      Mod.Value_sig (id, vty) -> add_value id vty env
    | Mod.Type_sig (id, decl) -> add_type id decl env
    | Mod.Module_sig (id, mty) -> add_module id mty env

  let add_signature (sg: Mod.signature) (env: t) : t =
    List.fold_left (fun env item -> add_spec item env) env sg

  let namespace_of = function
      Value _ -> Values | Type _ -> Types | Module _ -> Modules

  (* The components of the signature of the module p, as seen from outside:
    an identifier of the signature becomes a path through p. A component may
    mention one that comes after it, and a type may mention a value. *)
  let components (p: Path.t) (sg: Mod.signature) : (string * binding) list =
    let sub = List.fold_left (fun sub item ->
      let id = Mod.spec_ident item in
      Path.add_subst id (Path.access p (Ident.name id)) sub
    ) Path.none sg in
    List.map (fun item ->
      match Mod.subst_spec sub item with
        Mod.Value_sig (id, vty) -> (Ident.name id, Value vty)
      | Mod.Type_sig (id, decl) -> (Ident.name id, Type decl)
      | Mod.Module_sig (id, mty) -> (Ident.name id, Module mty)
    ) sg

  let rec find (ns: namespace) (path: Path.t) (env: t) : binding =
    match Path.split path, Path.as_ident path with
      Some (root, field), _ ->
        (match find Modules root env with
          Module (Mod.Signature sg) ->
            let found = List.find_opt (fun (name, binding) ->
              name = field && namespace_of binding = ns
            ) (components root sg) in
            (match found with
              Some (_, binding) -> binding
            | None ->
                error ~code:"E0508"
                  (Path.name root ^ " has no " ^ describe ns ^ " " ^ field))
        | _ ->
            error ~code:"E0509"
              (Path.name root ^ " is a functor: it has no components"))
    | None, Some id ->
        (match Ident.find_opt id env with
          Some binding when namespace_of binding = ns -> binding
        | _ ->
            error ~code:"E0508"
              ("unbound " ^ describe ns ^ " " ^ Path.name path))
    | None, None ->
        error ~code:"E0508" ("unbound " ^ describe ns ^ " " ^ Path.name path)

  let find_value (path: Path.t) (env: t) : Mod.Core.val_type =
    match find Values path env with
      Value vty -> vty
    | _ -> error (Path.name path ^ " is not a value")

  let find_type (path: Path.t) (env: t) : Mod.type_decl =
    match find Types path env with
      Type decl -> decl
    | _ -> error (Path.name path ^ " is not a type")

  let find_module (path: Path.t) (env: t) : Mod.mod_type =
    match find Modules path env with
      Module mty -> mty
    | _ -> error (Path.name path ^ " is not a module")

  let find_components (path: Path.t) (env: t) : (string * binding) list =
    match find_module path env with
      Mod.Signature sg -> components path sg
    | Mod.Functor_type _ ->
        error ~code:"E0509"
          (Path.name path ^ " is a functor: it has no components")

  let fold (f: Path.t -> binding -> 'a -> 'a) (env: t) (acc: 'a) : 'a =
    let rec visit acc (p, binding) =
      match binding with
        Value _ | Type _ -> f p binding acc
      | Module (Mod.Signature sg) ->
          List.fold_left (fun acc (name, binding) ->
            visit acc (Path.access p name, binding)
          ) acc (components p sg)
      | Module (Mod.Functor_type _) -> acc
    in
    List.fold_left (fun acc (id, binding) ->
      visit acc (Path.of_ident id, binding)
    ) acc (List.rev (Ident.to_list env))
end
