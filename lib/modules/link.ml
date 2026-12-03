(**
  module: Modules.Link
  description: Lays a module out flat: every definition and type under the
    path that reaches it from the outermost structure.
*)

open Common.Identifiers
open Syntax

module Mod_link (Mod: MOD_SYNTAX) = struct
  open Mod

  type 'tm program =
    { types: (Path.t * type_decl) list
    ; values: (Path.t * 'tm) list
    }

  (* instantiate gives a definition its place in the program: it puts paths
    for the identifiers of the structures around it. The members of the
    outermost structure keep their identifiers as paths. A constraint is
    dropped: a sealed module is its implementation. A module that is defined
    as a path stands for the module at that path. *)
  let link (instantiate: Path.subst -> 'tm -> 'tm) (str: 'tm structure)
      : 'tm program =
    let rec implementation = function
        Constraint (modl, _) -> implementation modl
      | modl -> modl in
    (* The substitution grows over the whole program: identifiers are
      unique, and a path through a module that stands for another one may
      occur anywhere after it *)
    let rec structure (prefix: Path.t option) acc str =
      let path_of id = match prefix with
          None -> Path.of_ident id
        | Some p -> Path.access p (Ident.name id) in
      let (sub, types, values) = acc in
      let sub = match prefix with
          None -> sub
        | Some _ ->
            List.fold_left (fun sub item ->
              let id = def_ident item in
              Path.add_subst id (path_of id) sub) sub str in
      List.fold_left (fun (sub, types, values) item ->
        match item with
          Value_str (id, tm) ->
            (sub, types, (path_of id, instantiate sub tm) :: values)
        | Type_str (id, decl) ->
            (sub, (path_of id, subst_typedecl sub decl) :: types, values)
        | Module_str (id, modl) ->
            (match implementation modl with
              Structure inner ->
                structure (Some (path_of id)) (sub, types, values) inner
            | Longident p ->
                (Path.add_alias (path_of id) (Path.path p sub) sub,
                 types, values)
            | Functor _ | Apply _ | Constraint _ ->
                error ("the module " ^ Ident.name id ^
                       " is not a structure: it cannot be linked yet"))
      ) (sub, types, values) str
    in
    let (_, types, values) = structure None (Path.none, [], []) str in
    { types = List.rev types; values = List.rev values }
end
