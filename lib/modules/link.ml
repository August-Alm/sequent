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

  (* A functor, with the paths of the identifiers in scope where it is
    defined *)
  type 'tm closure = { param: Ident.t; body: 'tm mod_term; scope: Path.subst }

  (* What a module is once it is evaluated at a path *)
  type 'tm value =
    (* a structure: its members are laid out under the path *)
      Placed
    (* the module at another path *)
    | Stands_for of Path.t
    | Closure of 'tm closure

  (* What is laid out so far, last first, and what the paths of the modules
    that are not structures stand for *)
  type 'tm state =
    { laid_types: (Path.t * type_decl) list
    ; laid_values: (Path.t * 'tm) list
    ; aliases: (Path.t * Path.t) list
    ; functors: (Path.t * 'tm closure) list
    }

  (* place gives a definition its place in the program: it puts paths for
    the identifiers of the structures around it. The members of the
    outermost structure keep their identifiers as paths. A constraint is
    dropped: a sealed module is its implementation. A module that is defined
    as a path stands for the module at that path. An application lays out
    the body of the functor under the path of the application, with the
    path of the argument for the parameter; copy makes each definition of
    it one that shares no variable with those of another application. *)
  let link ~(place: Path.subst -> 'tm -> 'tm) ~(copy: 'tm -> 'tm)
      (str: 'tm structure) : 'tm program =
    (* Paths for the identifiers in scope and for the modules that stand
      for others *)
    let paths scope state =
      List.fold_left (fun sub (from, target) ->
        Path.add_alias from target sub) scope state.aliases in
    let rec structure prefix ~copied scope state str =
      let path_of id = match prefix with
          None -> Path.of_ident id
        | Some p -> Path.access p (Ident.name id) in
      let scope = match prefix with
          None -> scope
        | Some _ ->
            List.fold_left (fun scope item ->
              let id = def_ident item in
              Path.add_subst id (path_of id) scope) scope str in
      List.fold_left (fun state item ->
        match item with
          Value_str (id, tm) ->
            let tm = place (paths scope state) tm in
            let tm = if copied then copy tm else tm in
            { state with laid_values = (path_of id, tm) :: state.laid_values }
        | Type_str (id, decl) ->
            let decl = subst_typedecl (paths scope state) decl in
            { state with laid_types = (path_of id, decl) :: state.laid_types }
        | Module_str (id, modl) ->
            let p = path_of id in
            (match eval ~copied scope state p modl with
              (state, Placed) -> state
            | (state, Stands_for q) ->
                { state with aliases = (p, q) :: state.aliases }
            | (state, Closure c) ->
                { state with functors = (p, c) :: state.functors })
      ) state str
    (* The module at path p *)
    and eval ~copied scope state p modl =
      match modl with
        Constraint (modl, _) -> eval ~copied scope state p modl
      | Structure inner ->
          (structure (Some p) ~copied scope state inner, Placed)
      | Functor (param, _, body) -> (state, Closure { param; body; scope })
      | Longident q ->
          let q = Path.path q (paths scope state) in
          let is_q (f, _) = Path.equal f q in
          (match List.find_opt is_q state.functors with
            Some (_, c) -> (state, Closure c)
          | None -> (state, Stands_for q))
      | Apply (funct, Longident arg) ->
          (match eval ~copied scope state p funct with
            (state, Closure c) ->
              let arg = Path.path arg (paths scope state) in
              eval ~copied:true (Path.add_subst c.param arg c.scope) state p
                c.body
          | (_, (Placed | Stands_for _)) ->
              error "a module that is not a functor is applied")
      | Apply (_, _) ->
          error "a functor can only be applied to the path of a module"
    in
    let state = structure None ~copied:false Path.none
      { laid_types = []; laid_values = []; aliases = []; functors = [] } str in
    { types = List.rev state.laid_types; values = List.rev state.laid_values }
end
