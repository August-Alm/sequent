(**
  module: Melcore.Module_lang
  description: Melcore as the base language of the module language.
*)

open Common.Identifiers
open Common.Uses
open Types.MelcoreTypes
open Terms

module Lang = struct
  type term = term_def
  type typed_term = typed_term_def

  (* The definition is known unless a signature hides it: types can call
    it. It is looked at only if one does. *)
  type val_type = { interface: def_sig; definition: term_def Lazy.t option }

  (* What is known of a type without a definition of it: a declared type by
    its declaration, an abstract type by the kinds of its parameters and the
    usage of its values *)
  type kind =
      Declared of dec
    | Abstract of { params: typ list; usage: use }

  (* A manifest type is a name for its body, at any arguments *)
  type def_type = { params: (Ident.t * typ) list; body: typ }

  let subst_valtype (sub: Path.subst) (v: val_type) : val_type =
    { interface = subst_paths_sig sub v.interface
    ; definition = Option.map (fun def ->
        lazy (subst_paths_def sub (Lazy.force def))) v.definition
    }

  let subst_kind (sub: Path.subst) (kind: kind) : kind =
    match kind with
      Declared dec -> Declared (subst_paths_dec sub dec)
    | Abstract { params; usage } ->
        Abstract { params = List.map (subst_paths sub) params; usage }

  let subst_deftype (sub: Path.subst) (d: def_type) : def_type =
    { params = map_params (subst_paths sub) d.params
    ; body = subst_paths sub d.body
    }
end

module Mod = Modules.Syntax.Mod_syntax(Lang)
module Env = Modules.Env.Env(Mod)

module Typing = struct
  module Core = Lang
  module Env = Env
  open Lang

  let error = Modules.Syntax.error

  (* What is wrong with something that has this name *)
  let type_error (name: string) (e: check_error) =
    raise (Modules.Syntax.Error
      [Common.Diagnostic.within name (Printing.check_error_diagnostic e)])

  (* What is wrong with a definition: it is named as the source names it.
    A parameter that is used wrongly is at its type, and what has no place
    of its own is at the name of the definition. *)
  let definition_error (def: term_def) (e: check_error)
      : Common.Diagnostic.t =
    match def.origin with
      Some origin ->
        let at_param = match e with
            UsageMismatch { var; _ } ->
              List.find_map (fun (x, span) ->
                if Ident.equal x var then Some span else None
              ) origin.params_at
          | _ -> None in
        Printing.check_error_diagnostic ~result_at:origin.result_at e
        |> Common.Diagnostic.within origin.shown
        |> Common.Diagnostic.locate
             (Option.value at_param ~default:origin.name_at)
    | None ->
        Common.Diagnostic.within (Path.name def.name)
          (Printing.check_error_diagnostic e)

  (* Manifest types *)

  (* The type that a manifest type only names, at any arguments *)
  let renamed (def: def_type) : Path.t option =
    match def.body with
      Sgn (target, vars)
        when List.length vars = List.length def.params
          && List.for_all2 (fun var (x, _) ->
              match var with TVar y -> Ident.equal x y | _ -> false
            ) vars def.params -> Some target
    | _ -> None

  (* Without all its arguments, a manifest type that does not name another
    type stays a name: a type of higher kind *)
  let unapplied (def: def_type) (args: typ list) : bool =
    renamed def = None && List.length args < List.length def.params

  (* Types name it as it is: no manifest type, or one of higher kind *)
  let stays (manifest: def_type option) : bool =
    match manifest with None -> true | Some def -> unapplied def []

  (* A manifest type at arguments, which are all it takes unless it only
    names another type *)
  let instantiate (name: Path.t) (def: def_type) (args: typ list) : typ =
    match renamed def with
      Some target -> Sgn (target, args)
    | None ->
        if List.length args <> List.length def.params then
          error ~code:"E0211" ("The type " ^ Path.name name ^ " expects " ^
            string_of_int (List.length def.params) ^ " arguments, got " ^
            string_of_int (List.length args));
        let sbs = List.fold_left2 (fun sbs (x, _) arg ->
          Ident.add x arg sbs) Ident.emptytbl def.params args in
        apply_fresh_subst sbs def.body

  (* The type with what each manifest type in it is a name for. A checker
    only sees such types: equal types are then equal as they stand. *)
  let rec expand (manifest: Path.t -> def_type option) (t: typ) : typ =
    let go = expand manifest in
    match t with
      Sgn (name, args) ->
        let args = List.map go args in
        (match manifest name with
          Some def when not (unapplied def args) ->
            go (instantiate name def args)
        | _ -> Sgn (name, args))
    | PromotedCtor (data, ctor, args) ->
        let args = List.map go args in
        (match manifest data with
          Some { body = Sgn (target, _); _ } ->
            let ctor = Path.access target (Path.basename ctor) in
            go (PromotedCtor (target, ctor, args))
        | _ -> PromotedCtor (data, ctor, args))
    | _ -> map_parts go t

  let manifest_in (env: Env.t) (name: Path.t) : def_type option =
    match Env.find_type name env with
      decl -> decl.manifest
    | exception Modules.Syntax.Error _ -> None

  let map_xtor (ty: typ -> typ) (x: xtor) : xtor =
    { x with
      quantified = map_params ty x.quantified
    ; existentials = map_params ty x.existentials
    ; argument_types = List.map (chiral_map ty) x.argument_types
    ; main = ty x.main
    }

  let map_dec (ty: typ -> typ) (d: dec) : dec =
    { d with
      param_kinds = List.map ty d.param_kinds
    ; type_args = List.map ty d.type_args
    ; xtors = List.map (map_xtor ty) d.xtors
    }

  (* What stands for an abstract type in the tables of the checker *)
  let abstract_dec (name: Path.t) (params: typ list) (usage: use) : dec =
    { name; data_sort = Common.Types.Data; usage; param_kinds = params
    ; type_args = []; xtors = [] }

  (* The manifest types that a type can name without all their arguments,
    as functions on types: see type_functions *)
  let functions (normal: typ -> typ) (manifests: (Path.t * def_type) list) =
    Path.of_list (List.filter_map (fun (path, def) ->
      if unapplied def [] then Some (path, (def.params, normal def.body))
      else None) manifests)

  (* The flat tables that the checker works on: every type and definition
    that the environment reaches. The definitions whose bodies are known are
    registered for use in types, and the manifest types with parameters as
    functions on types. Named without all its arguments, such a type is
    like an abstract one. *)
  let tables (env: Env.t) : tc_context =
    let normal = expand (manifest_in env) in
    let manifests = ref [] in
    let (decs, abstract, sigs, defs) =
      Env.fold (fun path binding (decs, abstract, sigs, defs) ->
        match binding with
          Env.Type { kind = Declared dec; manifest = None } ->
            (map_dec normal dec :: decs, abstract, sigs, defs)
        | Env.Type { kind = Abstract { params; usage }; manifest }
            when stays manifest ->
            Option.iter (fun def ->
              manifests := (path, def) :: !manifests) manifest;
            (abstract_dec path params usage :: decs, path :: abstract,
             sigs, defs)
        (* A name for another type: no type mentions it *)
        | Env.Type _ -> (decs, abstract, sigs, defs)
        | Env.Value v ->
            let defs = match v.definition with
                Some def ->
                  (path, lazy (map_def Fun.id Fun.id normal (Lazy.force def)))
                  :: defs
              | None -> defs in
            (decs, abstract, (path, map_sig normal v.interface) :: sigs, defs)
        | Env.Module _ -> (decs, abstract, sigs, defs)
      ) env ([], [], [], []) in
    let decs = List.rev decs in
    let is_abstract (d: dec) = List.exists (Path.equal d.name) abstract in
    Promote.register
      (List.filter (fun d -> not (is_abstract d)) decs) (Path.of_list defs);
    type_functions := functions normal !manifests;
    make_tc_context ~abstract decs (Path.of_list sigs)

  (* The usage of the values of a type. A type variable is unrestricted
    unless it is bound with a kind that says otherwise. *)
  let usage_in ?(bounds: (Ident.t * typ) list = []) (env: Env.t) (t: typ)
      : use =
    let decs = Env.fold (fun path binding decs ->
      match binding with
        Env.Type { kind = Declared dec; manifest = None } ->
          Path.add path dec decs
      | Env.Type { kind = Abstract { params; usage }; manifest }
          when stays manifest ->
          Path.add path (abstract_dec path params usage) decs
      | _ -> decs
    ) env empty_context.decs in
    let bound v =
      match List.find_opt (fun (x, _) -> Ident.equal x v) bounds with
        Some (_, k) -> kind_usage k
      | None -> Unr in
    typ_usage decs bound (expand (manifest_in env) t)

  (* The type of a value where it is mentioned *)
  let mention (env: Env.t) (s: def_sig) : typ =
    reference_type (usage_in ~bounds:s.type_params env) s

  (* What a manifest type is known by where its definition is hidden *)
  let deftype_kind (env: Env.t) (def: def_type) : kind =
    Abstract { params = List.map snd def.params; usage = usage_in env def.body }

  (* Interface of the checker of the module language *)

  (* An environment with the tables of the checker for it, which are made
    when something is first checked there *)
  type context = { env: Env.t; tables: tc_context Lazy.t }

  let context (env: Env.t) : context = { env; tables = lazy (tables env) }

  let valtype_of_term (def: term_def) : val_type =
    { interface = sig_of_def def; definition = Some (Lazy.from_val def) }

  let check_group (ctx: context) (terms: (Ident.t * term_def) list)
      : (Ident.t * (typed_term_def, Common.Diagnostic.t) result) list =
    List.map (fun (id, (def: term_def)) ->
      (id, Result.map_error (definition_error def)
        (check_definition (Lazy.force ctx.tables) def))
    ) terms

  let check_valtype (ctx: context) (v: val_type) : unit =
    match check_interface (Lazy.force ctx.tables) v.interface with
      Ok () -> ()
    | Error e -> type_error "a value specification" e

  let check_kind (ctx: context) (kind: kind) : unit =
    let ctx = Lazy.force ctx.tables in
    match kind with
      Declared dec ->
        (match check_declaration ctx dec with
          Ok () -> ()
        | Error e -> type_error (Path.name dec.name) e)
    | Abstract { params; _ } ->
        List.iter (fun k ->
          match valid_kind ctx.tyctx k with
            Ok () -> ()
          | Error e -> type_error "an abstract type" (KindError e)
        ) params

  let kind_deftype (ctx: context) (def: def_type) : kind =
    let tables = extend_tyvars (Lazy.force ctx.tables) def.params in
    (match infer_kind tables.tyctx def.body with
      Ok _ -> ()
    | Error e -> type_error "a manifest type" (KindError e));
    deftype_kind ctx.env def

  (* Equal once manifest types are expanded *)
  let same (env: Env.t) : typ -> typ -> bool =
    let normal = expand (manifest_in env) in
    fun t1 t2 -> equiv Ident.emptytbl (normal t1) (normal t2)

  let same_all (env: Env.t) (ts1: typ list) (ts2: typ list) : bool =
    List.length ts1 = List.length ts2 && List.for_all2 (same env) ts1 ts2

  (* The second binders as the first: they bind the same variables if their
    kinds agree *)
  let rename (binders1: (Ident.t * typ) list) (binders2: (Ident.t * typ) list)
      : (typ -> typ) option =
    if List.length binders1 <> List.length binders2 then None
    else
      let sbs = List.fold_left2 (fun sbs (x1, _) (x2, _) ->
        Ident.add x2 (TVar x1) sbs) Ident.emptytbl binders1 binders2 in
      Some (apply_fresh_subst sbs)

  let same_binders (env: Env.t) (as2: typ -> typ)
      (binders1: (Ident.t * typ) list) (binders2: (Ident.t * typ) list) =
    same_all env (List.map snd binders1)
      (List.map (fun (_, k) -> as2 k) binders2)

  (* The kinds of type parameters are compared with their usage bounds *)
  let valtype_match (env: Env.t) (v: val_type) (spec: val_type) : bool =
    let s1 = v.interface in
    let s2 = spec.interface in
    match rename s1.type_params s2.type_params with
      None -> false
    | Some as2 ->
        same_binders env as2 s1.type_params s2.type_params
        && same_binders env as2 s1.term_params s2.term_params
        && same env s1.return_type (as2 s2.return_type)

  let same_xtor (env: Env.t) (x1: xtor) (x2: xtor) : bool =
    Path.basename x1.name = Path.basename x2.name
    && List.length x1.quantified = List.length x2.quantified
    && (match rename (x1.quantified @ x1.existentials)
                (x2.quantified @ x2.existentials) with
         None -> false
       | Some as2 ->
           same_binders env as2 (x1.quantified @ x1.existentials)
             (x2.quantified @ x2.existentials)
           && same_all env (List.map strip_chirality x1.argument_types)
                (List.map (fun t -> as2 (strip_chirality t)) x2.argument_types)
           && same env x1.main (as2 x2.main))

  (* A type meets an abstract specification if its parameters are of those
    kinds and its values may be used as the specification says. It meets a
    declaration if it is that declaration. *)
  let kind_match (env: Env.t) (kind: kind) (spec: kind) : bool =
    match kind, spec with
      _, Abstract { params; usage } ->
        let (kind_params, kind_usage) = match kind with
            Declared dec -> (dec.param_kinds, dec.usage)
          | Abstract a -> (a.params, a.usage) in
        same_all env kind_params params && Use.leq kind_usage usage
    | Declared dec1, Declared dec2 ->
        dec1.data_sort = dec2.data_sort
        && dec1.usage = dec2.usage
        && same_all env dec1.param_kinds dec2.param_kinds
        && List.length dec1.xtors = List.length dec2.xtors
        && List.for_all2 (same_xtor env) dec1.xtors dec2.xtors
    | Abstract _, Declared _ -> false

  let deftype_equiv (env: Env.t) (_: kind) (d1: def_type) (d2: def_type)
      : bool =
    match rename d1.params d2.params with
      None -> false
    | Some as2 ->
        same_binders env as2 d1.params d2.params
        && same env d1.body (as2 d2.body)

  let deftype_of_path (path: Path.t) (kind: kind) : def_type =
    let kinds = match kind with
        Declared dec -> dec.param_kinds | Abstract { params; _ } -> params in
    let params = List.map (fun k -> (Ident.mk "a", k)) kinds in
    { params; body = Sgn (path, List.map (fun (x, _) -> TVar x) params) }
end

module Mod_typing = Modules.Typing.Mod_typing(Mod)(Env)(Typing)
module Link = Modules.Link.Mod_link(Mod)

(* What is wrong with a checked definition is reported in it, and at its
  name in the source *)
let in_definition (path: Path.t) (def: typed_term_def) (check: unit -> unit)
    : unit =
  try check () with Modules.Syntax.Error reports ->
    raise (Modules.Syntax.Error (List.map (fun report ->
      match def.origin with
        Some origin ->
          Common.Diagnostic.within origin.shown report
          |> Common.Diagnostic.locate origin.name_at
      | None -> Common.Diagnostic.within (Path.name path) report
    ) reports))

(* A cast only looks through sealing: where every type is what its
  implementation says, the type of the term is the type it is cast to *)
let rec check_casts (tm: typed_term) : unit =
  (match tm with
    TypedCast (t, ty) when not (equiv Ident.emptytbl (get_type t) ty) ->
      Common.Diagnostic.fail ~code:"E0701"
        ("Unsafe.cast{" ^
        Printing.typ_to_string ty ^ "} of a value of type " ^
        Printing.typ_to_string (get_type t) ^
        ", which is another type also where nothing is sealed")
  | _ -> ());
  List.iter check_casts (subterms tm)

(* A type without all its arguments stands for a type variable of higher
  kind. Its values are not wrapped as those of a codata type are, so it has
  to be a data type; where nothing is sealed, that is known. *)
let check_higher_kinds (decs: dec list)
    (defs: (Path.t * typed_term_def) list) : unit =
  let table = List.fold_left (fun table (d: dec) ->
    Path.add d.name d table) empty_context.decs decs in
  let unapplied_codata = function
      Sgn (name, args) ->
        (match Path.find_opt name table with
          Some d ->
            d.data_sort = Common.Types.Codata
            && List.length args < List.length d.param_kinds
        | None -> false)
    | _ -> false in
  let rec check t =
    if unapplied_codata t then
      Common.Diagnostic.fail ~code:"E0702"
        ~notes:["only a data type can stand for a type variable of higher \
          kind"]
        ("the codata type " ^
        Printing.typ_to_string t ^ " is used without all its arguments");
    List.iter check (parts t) in
  List.iter (fun (path, def) ->
    in_definition path def (fun () ->
      ignore (map_typed_def Fun.id Fun.id (fun t -> check t; t) def))
  ) defs

(* A program is the structure that its files are, and where the source
  defines the modules, types and values of it *)
type program =
  { structure: term_def Mod.structure
  ; places: Common.Diagnostic.span Ident.tbl
  }

(** Check a program and lay it out flat. Sealing is gone then: a type is
    what its implementation says. The tables of definitions usable in types
    and of functions on types are left filled for the flat program. *)
let check (program: program) : dec list * typed_definitions =
  let place id = Ident.find_opt id program.places in
  let program = program.structure in
  let (typed, _) = Mod_typing.type_structure ~place Env.empty program in
  let flat =
    Link.link ~place:subst_paths_typed_def ~copy:copy_typed_def typed in
  let source = Link.link ~place:subst_paths_def ~copy:copy_def program in
  let manifests = List.filter_map (fun (path, decl) ->
    Option.map (fun def -> (path, def)) decl.Mod.manifest) flat.types in
  let normal =
    let table = Path.of_list manifests in
    Typing.expand (fun name -> Path.find_opt name table) in
  type_functions := Typing.functions normal manifests;
  let decs = List.filter_map (fun (_, (decl: Mod.type_decl)) ->
    match decl with
      { kind = Declared dec; manifest = None } ->
        Some (Typing.map_dec normal dec)
    | _ -> None) flat.types in
  Promote.register decs (Path.of_list (List.map (fun (path, def) ->
    (path, lazy (map_def Fun.id Fun.id normal def))) source.values));
  (* As a table built by adding the definitions in source order *)
  let defs = List.rev_map (fun (path, def) ->
    (path, map_typed_def Fun.id Fun.id normal def)) flat.values in
  List.iter (fun (path, (def: typed_term_def)) ->
    in_definition path def (fun () -> check_casts def.body)) defs;
  check_higher_kinds decs defs;
  (decs, Path.of_list defs)
