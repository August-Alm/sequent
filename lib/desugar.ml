(**
  Module: Desugar
  Description: Convert surface syntax (Lang.Syntax) to Melcore AST.
  
  This module desugars the parsed surface language into the Melcore
  internal representation used for type checking.
*)

open Common.Identifiers
open Lang.Syntax
open Melcore.Types.MelcoreBase
module MT = Melcore.Types.MelcoreTypes
module Trm = Melcore.Terms
module Mod = Melcore.Module_lang.Mod
module Env = Melcore.Module_lang.Env
module Typing = Melcore.Module_lang.Typing
module StringMap = Utility.StringMap
module Prim = Common.Types.Prim
module D = Common.Diagnostic

type data_sort = Common.Types.data_sort

(* An error of the program. It is at the term, type or item around it. *)
let fail ?help (code: string) (message: string) = D.fail ?help ~code message

let names (scope: 'a StringMap.t) : string list =
  List.map fst (StringMap.bindings scope)

(* A named signature as the type of the modules that are values: its
  abstract types with their kinds, its manifest types, its values with the
  types that they have where they are mentioned, and the declarations made
  for it so far, by the abstract types that they are at *)
type package =
  { signature: string
  ; abstract: (Ident.t * MT.typ) list
  ; manifest: (Ident.t * Melcore.Module_lang.Lang.def_type) list
  ; values: (string * Trm.def_sig * MT.typ) list
  ; decs: (string list * MT.dec) list ref
  }

(* ===== CONTEXT FOR DESUGARING ===== *)

(* During desugaring we track:
  - type_vars: maps surface type variable names to internal Ident.t
  - term_vars: maps surface term variable names to internal Ident.t
  - type_symbols: maps type names (like "List") to their Path.t
  - xtor_symbols: maps constructor/destructor names to their (dec_path, xtor, polarity)
  - modules: maps the names of the modules in scope to their paths
  - signatures: the named signatures in scope
  - packages: those signatures as the types of values, innermost first;
    one is looked at when it is first used so
  - local_types: the types X.t of the modules that a term opens from
    values, at arguments; their values X.x are among term_vars
  - local_modules: those modules, by name
  - aliases: the modules in scope that stand for other modules
  - env: what the modules in scope declare; M.x is looked up there
  - monad: the module of the innermost do M { .. } around a term
  - scope: the names of the modules around, outermost first
  - places: where the modules, types and values are defined, as found so
    far *)
type conv_ctx =
  { type_vars: Ident.t StringMap.t
  ; term_vars: Ident.t StringMap.t
  ; type_symbols: (Path.t * data_sort * MT.dec Lazy.t) StringMap.t
  ; type_aliases: (type_args * ast_typ * Path.t) StringMap.t  (* the aliases of the group: parameters, body, path as a manifest type *)
  ; xtor_symbols: (Path.t * MT.xtor * data_sort) StringMap.t  (* dec_path, xtor, data_sort *)
  ; term_symbols: Path.t StringMap.t
  ; modules: Path.t StringMap.t
  ; signatures: Mod.mod_type StringMap.t
  ; packages: (string * package Lazy.t) list
  ; local_types: (MT.typ list -> MT.typ) StringMap.t
  ; local_modules: (string * package) list
  ; aliases: Path.subst
  ; env: Env.t
  ; monad: string option
  ; scope: string list
  ; places: (Ident.t * span) list ref
  }

(* The context of a program that nothing is known of yet *)
let empty_ctx () : conv_ctx =
  { type_vars = StringMap.empty
  ; term_vars = StringMap.empty
  ; type_symbols = StringMap.empty
  ; type_aliases = StringMap.empty
  ; xtor_symbols = StringMap.empty
  ; term_symbols = StringMap.empty
  ; modules = StringMap.empty
  ; signatures = StringMap.empty
  ; packages = []
  ; local_types = StringMap.empty
  ; local_modules = []
  ; aliases = Path.none
  ; env = Env.empty
  ; monad = None
  ; scope = []
  ; places = ref []
  }

let add_type_var ctx name id =
  { ctx with type_vars = StringMap.add name id ctx.type_vars }

let add_term_var ctx name id =
  { ctx with term_vars = StringMap.add name id ctx.term_vars }

(* A type of a name shadows an alias of that name *)
let add_type_symbol ctx name path pol sgn =
  { ctx with
    type_symbols = StringMap.add name (path, pol, sgn) ctx.type_symbols
  ; type_aliases = StringMap.remove name ctx.type_aliases
  }

let add_xtor_symbol ctx name dec_path xtor pol =
  { ctx with xtor_symbols = StringMap.add name (dec_path, xtor, pol) ctx.xtor_symbols }

let add_term_symbol ctx name path =
  { ctx with term_symbols = StringMap.add name path ctx.term_symbols }

let add_type_alias ctx name params ty path =
  { ctx with
    type_aliases = StringMap.add name (params, ty, path) ctx.type_aliases }

let lookup_type_var ctx name = StringMap.find_opt name ctx.type_vars
let lookup_type_alias ctx name = StringMap.find_opt name ctx.type_aliases
let lookup_term_var ctx name = StringMap.find_opt name ctx.term_vars

(* The path of the module that M or M.N names. If that module is known to
  stand for another one, the path of that one. *)
let module_path (ctx: conv_ctx) (name: string) : Path.t =
  match String.split_on_char '.' name with
    [] -> failwith "Empty module name"
  | root :: fields ->
      if List.mem_assoc root ctx.local_modules then
        fail "E0521" ("The module " ^ root ^ " is opened from a value: it has \
          only the types and values of its signature");
      (match StringMap.find_opt root ctx.modules with
        Some path ->
          Path.path (List.fold_left Path.access path fields) ctx.aliases
      | None ->
          fail "E0205" ?help:(D.did_you_mean root (names ctx.modules))
            ("Unbound module: " ^ root))

(* M.N.x names x in the module M.N: that module and x, if name is qualified *)
let qualified (ctx: conv_ctx) (name: string) : (Path.t * string) option =
  match String.rindex_opt name '.' with
    None -> None
  | Some i ->
      Some (module_path ctx (String.sub name 0 i),
            String.sub name (i + 1) (String.length name - i - 1))

(* What the environment has at a path, if anything *)
let find_opt (find: Path.t -> Env.t -> 'a) (ctx: conv_ctx) (p: Path.t)
    : 'a option =
  try Some (find p ctx.env) with Modules.Syntax.Error _ -> None

let lookup_type_symbol ctx name = StringMap.find_opt name ctx.type_symbols

(* The type that a name stands for at arguments, if it names a type that is
  not a local alias. A manifest type of a module is what it is a name for. *)
let type_of_name (ctx: conv_ctx) (name: string) (args: MT.typ list)
    : MT.typ option =
  let expand = Typing.expand (Typing.manifest_in ctx.env) in
  match qualified ctx name with
    None ->
      Option.map (fun (path, _, _) -> expand (MT.Sgn (path, args)))
        (lookup_type_symbol ctx name)
  | Some (m, x) ->
      let path = Path.access m x in
      Option.map (fun _ -> expand (MT.Sgn (path, args)))
        (find_opt Env.find_type ctx path)

let lookup_xtor_symbol ctx name =
  match qualified ctx name with
    None -> StringMap.find_opt name ctx.xtor_symbols
  | Some (m, x) ->
      (* The xtor of that name of one of the declared types of the module *)
      let of_binding = function
          Env.Type { Mod.kind = Declared dec; manifest = None } ->
            Option.map (fun xtor -> (dec.MT.name, xtor, dec.data_sort))
              (List.find_opt (fun (xtor: MT.xtor) ->
                Path.basename xtor.name = x) dec.xtors)
        | Env.Type _ | Env.Value _ | Env.Module _ -> None
      in
      Option.bind (find_opt Env.find_components ctx m) (fun components ->
        List.find_map (fun (_, binding) -> of_binding binding) components)

let lookup_term_symbol ctx name =
  match qualified ctx name with
    None -> StringMap.find_opt name ctx.term_symbols
  | Some (m, x) ->
      let path = Path.access m x in
      Option.map (fun _ -> path) (find_opt Env.find_value ctx path)

(* What a name that is not bound could be a misspelling of: for M.x a
  component of M, as fields finds them, or else a name in scope *)
let did_you_mean (ctx: conv_ctx) (name: string) (in_scope: string list)
    (fields: string * Env.binding -> string list) : string option =
  match qualified ctx name with
    None -> D.did_you_mean name in_scope
  | Some (m, x) ->
      let prefix = String.sub name 0 (String.length name - String.length x) in
      let components = Option.value ~default:[]
        (find_opt Env.find_components ctx m) in
      D.did_you_mean name
        (List.map (fun y -> prefix ^ y) (List.concat_map fields components))

(* A name of a term is a variable, a definition or an xtor *)
let unbound_name ?span (ctx: conv_ctx) (x: string) =
  let fields = function
      (y, Env.Value _) -> [y]
    | (_, Env.Type { Mod.kind = Declared dec; manifest = None }) ->
        List.map (fun (xtor: MT.xtor) -> Path.basename xtor.name) dec.xtors
    | (_, (Env.Type _ | Env.Module _)) -> [] in
  let in_scope =
    names ctx.term_vars @ names ctx.term_symbols @ names ctx.xtor_symbols in
  D.fail ?span ?help:(did_you_mean ctx x in_scope fields) ~code:"E0201"
    ("Unbound name: " ^ x)

let unbound_xtor ?span (ctx: conv_ctx) (where: string) (x: string) =
  let fields = function
      (_, Env.Type { Mod.kind = Declared dec; manifest = None }) ->
        List.map (fun (xtor: MT.xtor) -> Path.basename xtor.name) dec.xtors
    | (_, (Env.Type _ | Env.Value _ | Env.Module _)) -> [] in
  D.fail ?span ?help:(did_you_mean ctx x (names ctx.xtor_symbols) fields)
    ~code:"E0202" ("Unbound constructor in " ^ where ^ ": " ^ x)

let unbound_type (ctx: conv_ctx) (x: string) =
  let fields = function
      (y, Env.Type _) -> [y] | (_, (Env.Value _ | Env.Module _)) -> [] in
  let in_scope =
    names ctx.type_vars @ names ctx.type_symbols @ names ctx.type_aliases
    @ names ctx.local_types @ ["int"; "bool"; "float"; "unit"] in
  fail "E0203" ?help:(did_you_mean ctx x in_scope fields)
    ("Unbound type: " ^ x)

(* The value x of the module of the do around, and what it declares: form
  is what stands for a call of it. A module that is opened from a value has
  it as a variable. *)
let monad_member (ctx: conv_ctx) (form: string) (x: string)
    : Trm.term * Trm.def_sig =
  match ctx.monad with
    None -> fail "E0608" (form ^ " outside of do M { .. }")
  | Some m ->
      let name = m ^ "." ^ x in
      let missing () =
        fail "E0609" (form ^ " in do " ^ m ^ ": the module has no " ^ x) in
      (match List.assoc_opt m ctx.local_modules with
        Some p ->
          (match lookup_term_var ctx name,
                 List.find_opt (fun (y, _, _) -> y = x) p.values with
            Some id, Some (_, s, _) -> (Trm.Var id, s)
          | _ -> missing ())
      | None ->
          (match lookup_term_symbol ctx name with
            Some path -> (Trm.Sym path, (Env.find_value path ctx.env).interface)
          | None -> missing ()))

(* How bind uses the function that is its last parameter: the rest of a
  block is a one-shot function if bind takes one *)
let continuation_use (bind: Trm.def_sig) : Common.Uses.use =
  match List.rev bind.term_params with
    (_, ty) :: _ ->
      (match MT.as_arrow ty with Some (u, _, _) -> u | None -> Unr)
  | [] -> Unr

(* ===== KIND CONVERSION ===== *)

(* In the new type system, kinds are represented as types:
  Base (Typ u) = kind of inhabitable types whose values are used as u says
  Arrow = higher kinds
  Sgn = promoted data types (e.g., nat)
  PromotedCtor = promoted constructors (e.g., zero, succ(n)) *)
let default_kind = MT.Base (Typ Unr)

(* The kind of a binder with a usage: {lin a: k}. Only types have values. *)
let bounded_kind (u: Common.Uses.use) (k: MT.typ) : MT.typ =
  let rec of_types = function
      MT.Base _ -> true | MT.Arrow (_, result) -> of_types result | _ -> false in
  if of_types k then MT.bounded u k
  else fail "E0214" "A usage bound is for a variable that stands for types"

(* Convert an AST kind to a Melcore type (used as a kind).
  - type -> Base (Typ Unr)
  - k1 -> k2 -> Arrow
  - name(args) -> either Sgn (for data types) or PromotedCtor (for constructors) *)
let rec kind_of_ast_ctx (ctx: conv_ctx) : ast_kind -> MT.typ = function
    AST_KStar -> default_kind
  | AST_KArrow (k1, k2) -> MT.Arrow (kind_of_ast_ctx ctx k1, kind_of_ast_ctx ctx k2)
  | AST_KBound (u, k) -> bounded_kind u (kind_of_ast_ctx ctx k)
  | AST_KApp (name, args) ->
      let args' = List.map (kind_of_ast_ctx ctx) args in
      (* Check if name is a type symbol (data/codata type) *)
      (match type_of_name ctx name args' with
        Some kind -> kind
      | None ->
          (* Check if it's a constructor *)
          (match lookup_xtor_symbol ctx name with
            Some (data_path, xtor, _ds) ->
              MT.PromotedCtor (data_path, xtor.name, args')
          | None ->
              fail "E0204"
                ?help:(D.did_you_mean name
                  (names ctx.type_symbols @ names ctx.xtor_symbols))
                ("Unknown kind: " ^ name)))

(* kind_of_ast without context - only works for simple kinds (type, arrows) *)
let rec kind_of_ast : ast_kind -> MT.typ = function
    AST_KStar -> default_kind
  | AST_KArrow (k1, k2) -> MT.Arrow (kind_of_ast k1, kind_of_ast k2)
  | AST_KBound (u, k) -> bounded_kind u (kind_of_ast k)
  | AST_KApp (name, _) -> failwith ("Cannot resolve kind " ^ name ^ " without context")

(* Extract parameter kinds from a kind (e.g., type -> type -> type
  gives [type; type])
  For promoted types (e.g., type -> nat -> type), needs context to resolve. *)
let rec params_of_kind_ctx (ctx: conv_ctx) : ast_kind -> MT.typ list = function
    AST_KStar -> []
  | AST_KArrow (k1, k2) -> kind_of_ast_ctx ctx k1 :: params_of_kind_ctx ctx k2
  | AST_KBound (_, k) -> params_of_kind_ctx ctx k
  | AST_KApp _ -> []  (* Promoted types don't contribute parameters *)

(* params_of_kind without context - only for initial collection pass *)
let rec params_of_kind : ast_kind -> MT.typ list = function
    AST_KStar -> []
  | AST_KArrow (k1, k2) -> kind_of_ast k1 :: params_of_kind k2
  | AST_KBound (_, k) -> params_of_kind k
  | AST_KApp _ -> []

(* ===== TYPE ALIAS SUBSTITUTION ===== *)

(* Substitute type variable names in AST types (for expanding type aliases) *)
let rec subst_ast_typ (subst: (string * ast_typ) list) (ty: ast_typ) : ast_typ =
  let re node = { ty with node } in
  match ty.node with
    AST_TyVar x ->
      (match List.assoc_opt x subst with
        Some replacement -> replacement
      | None -> ty)
  | AST_TyApp (t, args) ->
      re (AST_TyApp (subst_ast_typ subst t, List.map (subst_ast_typ subst) args))
  | AST_TyFun (u, t1, t2) ->
      re (AST_TyFun (u, subst_ast_typ subst t1, subst_ast_typ subst t2))
  | AST_TyAll ((x, k), t) ->
      (* Remove shadowed binding from substitution *)
      let subst' = List.filter (fun (y, _) -> y <> x) subst in
      re (AST_TyAll ((x, k), subst_ast_typ subst' t))
  | AST_TyPackage (s, types) ->
      re (AST_TyPackage (s,
        List.map (fun (t, ty) -> (t, subst_ast_typ subst ty)) types))

(* The names in the body of an alias that its arguments do not replace *)
let rec free_names (params: string list) (ty: ast_typ) : string list =
  match ty.node with
    AST_TyVar x -> if List.mem x params then [] else [x]
  | AST_TyApp (t, args) -> List.concat_map (free_names params) (t :: args)
  | AST_TyFun (_, t1, t2) -> free_names params t1 @ free_names params t2
  | AST_TyAll ((x, _), t) ->
      free_names (List.filter (fun y -> y <> x) params) t
  | AST_TyPackage (_, types) ->
      List.concat_map (fun (_, ty) -> free_names params ty) types

(* An alias that mentions itself, also through other aliases, would be
  expanded forever *)
let check_aliases_acyclic (ctx: conv_ctx) : unit =
  let rec visit (expanding: string list) (name: string) =
    match lookup_type_alias ctx name with
      None -> ()
    | Some (params, body, _) ->
        if List.mem name expanding then
          D.fail ~span:body.span ~code:"E0212"
            ("Type alias " ^ name ^ " is defined in terms of itself");
        List.iter (visit (name :: expanding))
          (free_names (List.map fst params) body)
  in
  StringMap.iter (fun name _ -> visit [] name) ctx.type_aliases

(* ===== MODULES AS VALUES ===== *)

(* A type of the signature at types for its abstract types. Its manifest
  types are what they stand for. *)
let package_typ (p: package) (types: (Ident.t * MT.typ) list) (t: MT.typ)
    : MT.typ =
  let find table name =
    Option.bind (Path.as_ident name) (fun id ->
      List.find_map (fun (x, found) ->
        if Ident.equal x id then Some found else None) table) in
  let rec go t =
    match t with
      MT.Sgn (name, args) ->
        let args = List.map go args in
        (match find types name with
          Some head -> MT.app head args
        | None ->
            if Option.is_some (find p.manifest name) then
              fail "E0522" ("The signature " ^ p.signature ^ " is not the type \
                of a value: it mentions its type " ^ Path.name name ^
                " without all the arguments");
            MT.Sgn (name, args))
    | _ -> MT.map_parts go t in
  go (Typing.expand (find p.manifest) t)

(* The type of the modules of a signature as values, at some of its
  abstract types: a declaration with one constructor, which hides the other
  abstract types and holds the values *)
let package_dec (p: package) (at: string list) : MT.dec =
  let names = List.map (fun (id, _) -> Ident.name id) p.abstract in
  List.iter (fun t ->
    if not (List.mem t names) then
      fail "E0523" ?help:(D.did_you_mean t names)
        ("The signature " ^ p.signature ^ " has no abstract type " ^ t)
  ) at;
  let at = List.filter (fun t -> List.mem t at) names in
  match List.assoc_opt at !(p.decs) with
    Some dec -> dec
  | None ->
      let path = Path.of_ident (Ident.mk ("(module " ^ String.concat ""
        (p.signature :: List.map (fun t -> " with type " ^ t) at) ^ ")")) in
      let vars = List.map (fun (id, k) ->
        (id, (Ident.mk (Ident.name id), k))) p.abstract in
      let types = List.map (fun (id, (v, _)) -> (id, MT.TVar v)) vars in
      let (quantified, existentials) = List.partition (fun (v, _) ->
        List.mem (Ident.name v) at) (List.map snd vars) in
      let dec =
        { MT.name = path; data_sort = Data; usage = Unr
        ; param_kinds = List.map (fun (_, k) -> MT.plain_kind k) quantified
        ; type_args = []
        ; xtors =
            [ { MT.name = Path.access path "pack"
              ; quantified; existentials
              ; argument_types = List.map (fun (_, _, ty) ->
                  MT.prd (package_typ p types ty)) p.values
              ; main = MT.Sgn (path,
                  List.map (fun (v, _) -> MT.TVar v) quantified)
              ; original_index = 0 } ] } in
      p.decs := (at, dec) :: !(p.decs);
      dec

(* ===== TYPE CONVERSION ===== *)

(* Type parameters as binders, and the context with them in scope *)
let type_params_of_ast (ctx: conv_ctx) (params: type_args)
    : (Ident.t * MT.typ) list * conv_ctx =
  let params, ctx =
    List.fold_left (fun (acc, ctx) (x, k_opt) ->
      let k = match k_opt with Some k -> kind_of_ast_ctx ctx k | None -> default_kind in
      let x_id = Ident.mk x in
      ((x_id, k) :: acc, add_type_var ctx x x_id)
    ) ([], ctx) params
  in
  (List.rev params, ctx)

let rec typ_of_ast (ctx: conv_ctx) (ty: ast_typ) : MT.typ =
  D.located ty.span (fun () ->
  match ty.node with
    AST_TyVar x ->
      (* Check for primitive types first *)
      (match x with
        "int" -> MT.Ext Int
      | "bool" -> MT.Ext Bool
      | "float" -> MT.Ext Float
      | "unit" -> MT.unit_sgn
      | _ ->
          match StringMap.find_opt x ctx.local_types with
            Some at -> at []
          | None ->
          (* Check if it's a type alias *)
          (match lookup_type_alias ctx x with
            Some ([], aliased_ty, _) -> typ_of_ast ctx aliased_ty
          | Some alias -> alias_name ctx alias []
          | None ->
              (* Check if it's a type symbol (data/codata) *)
              (match type_of_name ctx x [] with
                Some t -> t
              | None ->
                  (* Check if it's a promoted constructor *)
                  (match lookup_xtor_symbol ctx x with
                    Some (data_path, xtor, _ds) ->
                      MT.PromotedCtor (data_path, xtor.name, [])
                  | None ->
                      (* Otherwise look it up as a type variable. *)
                      (match lookup_type_var ctx x with
                        Some id -> MT.TVar id
                      | None ->
                          (* Or as a definition without parameters *)
                          (match lookup_term_symbol ctx x with
                            Some path -> MT.PromotedFun (path, [])
                          | None -> unbound_type ctx x))))))

  | AST_TyApp (t, args) ->
      (* Type application: could be List(int), algebra(b)(c), succ(n) etc.
        Handle curried applications by collecting all args.
        If the head is a type symbol name, we create Sgn(name, all_args).
        If the head is a promoted constructor, we create PromotedCtor.
        Special case: dest(a) becomes MT.Dest(a). *)
      let rec collect_ty_app (head: ast_typ) acc =
        match head.node with
          AST_TyApp (h, more_args) -> collect_ty_app h (more_args @ acc)
        | _ -> (head, acc)
      in
      let (head, all_args) = collect_ty_app t args in
      (* Special case: dest(a) is the primitive destination type *)
      (match head.node, all_args with
        AST_TyVar "dest", [a] -> MT.Dest (typ_of_ast ctx a)
      | AST_TyVar "unit", [] -> MT.unit_sgn
      | AST_TyVar "lack", [a; b] -> MT.lack_sgn (typ_of_ast ctx a) (typ_of_ast ctx b)
      | _ ->
          (match head.node with
            AST_TyVar name when StringMap.mem name ctx.local_types ->
              StringMap.find name ctx.local_types
                (List.map (typ_of_ast ctx) all_args)
          | AST_TyVar name ->
              (* Check if it's a type alias first *)
              (match lookup_type_alias ctx name with
                Some ((params, body, _) as alias) ->
                  if List.length params < List.length all_args then
                    fail "E0211" ("Type alias " ^ name ^ " expects " ^ 
                              string_of_int (List.length params) ^ " arguments, got " ^
                              string_of_int (List.length all_args))
                  else if List.length all_args < List.length params then
                    alias_name ctx alias (List.map (typ_of_ast ctx) all_args)
                  else
                    (* Substitute parameters with arguments in the alias body *)
                    let param_names = List.map fst params in
                    let subst = List.combine param_names all_args in
                    let expanded = subst_ast_typ subst body in
                    typ_of_ast ctx expanded
              | None ->
                  let all_args' = List.map (typ_of_ast ctx) all_args in
                  (match type_of_name ctx name all_args' with
                    Some t -> t
                  | None ->
                      (* Check if it's a promoted constructor *)
                      (match lookup_xtor_symbol ctx name with
                        Some (data_path, xtor, _ds) ->
                          MT.PromotedCtor (data_path, xtor.name, all_args')
                      | None ->
                          (* A type variable of higher kind at arguments *)
                          (match lookup_type_var ctx name with
                            Some id -> MT.app (MT.TVar id) all_args'
                          | None ->
                              (* Or the call of a definition *)
                              (match lookup_term_symbol ctx name with
                                Some path -> MT.PromotedFun (path, all_args')
                              | None -> unbound_type ctx name)))))
          | _ ->
              (* Complex type in function position - not supported *)
              fail "E0213" "Complex type application not supported"))

  | AST_TyFun (u, t1, t2) -> (* TODO: Is this really correct? Doesn't handle polarization *)
      MT.arrow_sgn u (typ_of_ast ctx t1) (typ_of_ast ctx t2)

  | AST_TyAll ((x, k_opt), t) ->
      let k = match k_opt with Some k -> kind_of_ast_ctx ctx k | None -> default_kind in
      let x_id = Ident.mk x in
      let ctx' = add_type_var ctx x x_id in
      MT.Forall (x_id, k, typ_of_ast ctx' t)

  | AST_TyPackage package ->
      let (_, dec, at) = package_at ctx package in
      MT.Sgn (dec.name, at))

(* The declaration for S with type t = a .., and the types that it is at *)
and package_at (ctx: conv_ctx) ((s, types): ast_package)
    : package * MT.dec * MT.typ list =
  let p = match List.assoc_opt s ctx.packages with
      Some p -> Lazy.force p
    | None ->
        fail "E0206" ?help:(D.did_you_mean s (names ctx.signatures))
          ("Unbound signature: " ^ s) in
  let dec = package_dec p (List.map fst types) in
  (p, dec, List.map (fun (v, _) ->
    typ_of_ast ctx (List.assoc (Ident.name v) types)
  ) (List.hd dec.xtors).quantified)

(* An alias of the group without all its arguments: the type of higher kind
  that it is as a manifest type *)
and alias_name (ctx: conv_ctx) ((params, body, path): type_args * ast_typ * Path.t)
    (args: MT.typ list) : MT.typ =
  let (params, inner) = type_params_of_ast ctx params in
  let def = { Melcore.Module_lang.Lang.params; body = typ_of_ast inner body } in
  match Typing.renamed def with
    Some target -> MT.Sgn (target, args)
  | None -> MT.Sgn (path, args)

(* ===== SIGNATURE BUILDING ===== *)

(* Build all type signatures at once, handling mutual recursion properly.
  This uses a two-phase approach:
  1. Create all paths and register them with placeholder lazy signatures
  2. Build the actual signatures, which can reference any type via the context
  The key is that the lazy signatures capture the context at the time they're forced,
  so mutual references work correctly. *)

(* First pass: create all type symbols with placeholder signatures that will 
  be replaced in the second pass. We use empty param_kinds here since the
  actual kinds will be resolved in build_signatures when the full context
  is available (needed for promoted data types like nat in "type -> nat -> type"). *)
let collect_type_symbols (ctx: conv_ctx) (tdefs: ast_type_def list) : conv_ctx =
  let ctx = List.fold_left (fun ctx tdef ->
    match tdef with
      AST_TyAlias (name, params, ty) ->
        add_type_alias ctx name params ty (Path.of_string name)
    | AST_TyData dec ->
        let path = Path.of_string dec.name in
        (* Create placeholder with empty params - will be replaced in build_signatures *)
        let sgn = lazy { MT.name = path; data_sort = Data; usage = dec.usage; param_kinds = []; type_args = []; xtors = [] } in
        add_type_symbol ctx dec.name path Data sgn
    | AST_TyCode dec ->
        let path = Path.of_string dec.name in
        let sgn = lazy { MT.name = path; data_sort = Codata; usage = dec.usage; param_kinds = []; type_args = []; xtors = [] } in
        add_type_symbol ctx dec.name path Codata sgn
    | AST_TyAbstract (name, usage, _) ->
        let path = Path.of_string name in
        add_type_symbol ctx name path Data
          (lazy (Typing.abstract_dec path [] usage))
  ) ctx tdefs in
  check_aliases_acyclic ctx;
  ctx

(* Convert an xtor declaration to internal representation. *)

(* Helper: collect free type variables (as Ident.t) in a type *)
let rec free_type_vars_in_typ (t: MT.typ) : Ident.t list =
  match t with
    MT.TVar v -> [v]
  | MT.Forall (v, k, body) -> 
      let fv = free_type_vars_in_typ body in
      List.filter (fun x -> not (Ident.equal x v)) fv @
      free_type_vars_in_typ k
  | _ -> List.concat_map free_type_vars_in_typ (MT.parts t)

(* Does a type call a definition? *)
let rec calls_definition (t: MT.typ) : bool =
  match t with
    MT.PromotedFun _ -> true
  | _ -> List.exists calls_definition (MT.parts t)

(* An xtor is named under its type: dec_path.name *)
let xtor_of_ast (ctx: conv_ctx) (dec_path: Path.t) (ds: Common.Types.data_sort) (idx: int) (xtor: ast_xtor) : MT.xtor =
  (* Build context with type parameters *)
  let params, ctx' =
    List.fold_left (fun (acc, ctx_acc) (x, k_opt) ->
      let k = match k_opt with Some k -> kind_of_ast_ctx ctx_acc k | None -> default_kind in
      let x_id = Ident.mk x in
      ((x_id, k) :: acc, add_type_var ctx_acc x x_id)
    ) ([], ctx) xtor.type_args
  in
  let params = List.rev params in
  
  (* Convert argument types *)
  let arg_types = List.map (typ_of_ast ctx') xtor.term_args in
  
  (* For data types: args -> parent(params)
    For codata types: parent(params) -> args -> result
    The last type in term_args is the main/result type *)
  let arguments, main_from_ast =
    match ds with
      Common.Types.Data ->
      (* Data: all args are arguments, main is parent(params) *)
      (* Data: all but last are arguments, last is main (must be parent applied to type args) *)
      (match List.rev arg_types with
        [] -> failwith ("Constructor " ^ xtor.name ^ " must have a return type")
      | main :: rev_args -> (List.rev rev_args, main))
    | Common.Types.Codata ->
      (* Codata: first is "this" (main), rest are arguments including result.
        argument_types is stored reversed (arg0 first where arg0 is the result).
        Surface: main -> argN -> ... -> arg0
        Storage: [arg0; ...; argN] = reverse of (rest) *)
      (match arg_types with
        [] -> failwith ("Destructor " ^ xtor.name ^ " must have a receiver type")
      | main :: args -> (List.rev args, main))
  in

  (* Matching could not tell if the xtor applies *)
  if calls_definition main_from_ast then begin
    let written = match ds with
        Common.Types.Data -> List.nth_opt (List.rev xtor.term_args) 0
      | Common.Types.Codata -> List.nth_opt xtor.term_args 0 in
    D.fail ?span:(Option.map (fun (ty: ast_typ) -> ty.span) written)
      ~code:"E0216" ("The " ^
      (if ds = Common.Types.Data then "result" else "receiver") ^
      " type of " ^ xtor.name ^ " must not call a definition")
  end;
  
  (* Wrap arguments as chiral types; only destinations are linear *)
  let chiral_args = List.map MT.prd arguments in
  
  (* Split params into quantified vs existentials:
    - quantified: params that appear free in the main type (determine the declaration's type args)
    - existentials: params that don't appear in main type (independently chosen by the xtor)
    
    For example, in: fold: {d}{r} foldable(d) -> algebra(d)(r) -> r
    - main = foldable(d), so d is quantified
    - r doesn't appear in main, so r is existential *)
  let main_free_vars = free_type_vars_in_typ main_from_ast in
  let is_quantified (v, _k) = List.exists (Ident.equal v) main_free_vars in
  let quantified = List.filter is_quantified params in
  let existentials = List.filter (fun p -> not (is_quantified p)) params in
  
  { MT.name = Path.access dec_path xtor.name
  ; quantified = quantified
  ; existentials = existentials
  ; argument_types = chiral_args
  ; main = main_from_ast
  ; original_index = idx
  }

(* Build a signature with self-referential lazy.
  Uses OCaml's recursive value binding to create a lazy that references itself. *)
let build_recursive_signature 
    (ctx: conv_ctx) (path: Path.t) (dec: ast_type_dec) (ds: Common.Types.data_sort) 
    : MT.dec Lazy.t =
  (* Create a recursive lazy that contains itself *)
  let rec lazy_sgn = lazy begin
    (* Create a modified context where this type maps to our recursive lazy *)
    let ctx = add_type_symbol ctx dec.name path ds lazy_sgn in
    (* Now resolve the kind with full context *)
    let params = params_of_kind_ctx ctx dec.kind in
    let xtors = List.mapi (xtor_of_ast ctx path ds) dec.clauses in
    {MT.name = path; data_sort = ds; usage = dec.usage; param_kinds = params; type_args = []; xtors = xtors}
  end in
  lazy_sgn

(* Second pass: build signatures with proper recursive references.
  We need to process types in order so that promoted constructors are
  available when referenced in later type definitions (e.g., nat's zero/succ
  must be available when processing vec). *)
let build_signatures (ctx: conv_ctx) (tdefs: ast_type_def list) : conv_ctx =
  (* Process each type definition, building its signature AND registering its xtors
    before moving to the next type. This ensures promoted constructors are available. *)
  List.fold_left (fun ctx tdef ->
    match tdef with
      AST_TyAlias _ -> ctx
    | AST_TyData dec ->
        let (path, _, _) =
          match lookup_type_symbol ctx dec.name with
            Some x -> x
          | None -> failwith ("Type symbol not found: " ^ dec.name)
        in
        let lazy_sgn = build_recursive_signature ctx path dec Common.Types.Data in
        let ctx = add_type_symbol ctx dec.name path Data lazy_sgn in
        (* Force the signature and register xtors immediately *)
        let sgn = Lazy.force lazy_sgn in
        List.fold_left (fun ctx (xtor: MT.xtor) ->
          add_xtor_symbol ctx (Path.basename xtor.name) sgn.name xtor Data
        ) ctx sgn.xtors
    | AST_TyCode dec ->
        let (path, _, _) =
          match lookup_type_symbol ctx dec.name with
            Some x -> x
          | None -> failwith ("Type symbol not found: " ^ dec.name)
        in
        let lazy_sgn = build_recursive_signature ctx path dec Common.Types.Codata in
        let ctx = add_type_symbol ctx dec.name path Codata lazy_sgn in
        (* Force the signature and register xtors immediately *)
        let sgn = Lazy.force lazy_sgn in
        List.fold_left (fun ctx (xtor: MT.xtor) ->
          add_xtor_symbol ctx (Path.basename xtor.name) sgn.name xtor Codata
        ) ctx sgn.xtors
    | AST_TyAbstract (name, usage, kind) ->
        let (path, _, _) =
          match lookup_type_symbol ctx name with
            Some x -> x
          | None -> failwith ("Type symbol not found: " ^ name)
        in
        add_type_symbol ctx name path Data
          (lazy (Typing.abstract_dec path (params_of_kind_ctx ctx kind) usage))
  ) ctx tdefs

(* ===== TERM CONVERSION ===== *)

(* Helper to collect applications and instantiations from an AST term.
  Returns (head, ty_args, tm_args) where head is the base term being applied. *)
let rec collect_apps (trm: ast) : ast * ast_typ list * ast list =
  match trm.node with
    AST_App (t, u) ->
      let head, ty_args, tm_args = collect_apps t in
      (head, ty_args, tm_args @ [u])
  | AST_Ins (t, ty) ->
      let head, ty_args, tm_args = collect_apps t in
      if tm_args <> [] then
        D.fail ~span:ty.span ~code:"E0601"
          "Type instantiation after term application is not allowed"
      else
        (head, ty_args @ [ty], tm_args)
  | _ -> (trm, [], [])

(* A call with each argument &y as y, and those y. Only the arguments of
  the call itself count, not what is inside of them. *)
let rec without_lending (trm: ast) : ast * string list =
  let plain (arg: ast) =
    match arg.node with AST_Lent y -> { arg with node = AST_Var y } | _ -> arg in
  let lent (arg: ast) = match arg.node with AST_Lent y -> [y] | _ -> [] in
  match trm.node with
    AST_App (f, arg) ->
      let (f', ys) = without_lending f in
      ({ trm with node = AST_App (f', plain arg) }, ys @ lent arg)
  | AST_Ins (f, ty) ->
      let (f', ys) = without_lending f in
      ({ trm with node = AST_Ins (f', ty) }, ys)
  | AST_Xtor (name, tys, args) ->
      ({ trm with node = AST_Xtor (name, tys, List.map plain args) },
       List.concat_map lent args)
  | _ -> (trm, [])

(* For let x = f(&y) in u, and for the let! of it: the call f(y), the
  names x and y of the pair that it gives, and u, in which x has its type
  if one is written. None if no argument has an &. *)
let lent_call (form: string) (trm: ast) (x: binder) (ty_opt: ast_typ option)
    (t: ast) (u: ast) : (ast * string list * ast) option =
  match without_lending t with
    (_, []) -> None
  | (_, [y]) when x.node = y ->
      fail "E0605" (form ^ " " ^ x.node ^ " = f(&" ^ x.node ^ "): the result \
        and what comes back need two names")
  | (call, [y]) ->
      let u = match ty_opt with
          None -> u
        | Some _ ->
            { trm with node =
                AST_Let (x, ty_opt, { node = AST_Var x.node; span = x.span }, u) } in
      Some (call, [x.node; y], u)
  | (_, _) -> fail "E0606" "Only one argument of a call can have an &"

(* The operators on memory are the names of Unsafe, which is no module that
  a program defines: they come before whatever else a name could be, and
  only as a call with all arguments. This is the one place that knows them.
  The arguments are converted by term and typ, and only if the name is one. *)
let unsafe_operator (term: ast -> Trm.term) (typ: ast_typ -> MT.typ)
    (name: string) (ty_args: ast_typ list) (args: ast list)
    : Trm.term option =
  let call ?(ty_params=0) (params: int) (make: Trm.term list -> Trm.term) =
    if List.length ty_args > ty_params then
      fail "E0602" (name ^
        (if ty_params = 0 then " takes no type argument"
         else " takes one type argument"))
    else if List.length args <> params then
      fail "E0602" (Printf.sprintf "%s takes %d argument%s, not %d" name params
        (if params = 1 then "" else "s") (List.length args))
    else Some (make (List.map term args))
  in
  let unop op = call 1 (fun args -> Trm.Unop (op, List.hd args)) in
  let binop op =
    call 2 (fun args -> Trm.Binop (op, List.nth args 0, List.nth args 1)) in
  match name with
    "Unsafe.words" -> unop Common.External.Words
  | "Unsafe.release" -> unop Common.External.Release
  | "Unsafe.peek" -> unop Common.External.Peek
  | "Unsafe.peek8" -> unop Common.External.Peek8
  | "Unsafe.poke" -> binop Common.External.Poke
  | "Unsafe.poke8" -> binop Common.External.Poke8
  | "Unsafe.slot" -> binop Common.External.Slot
  | "Unsafe.to_float" -> unop Common.External.ToFloat
  | "Unsafe.to_int" -> unop Common.External.ToInt
  | "Unsafe.float_of_bits" -> unop Common.External.OfBits
  | "Unsafe.bits_of_float" -> unop Common.External.Bits
  | "Unsafe.own" -> unop Common.External.Own
  | "Unsafe.take" ->
      call ~ty_params:1 1 (fun args ->
        Trm.Take (Option.map typ (List.nth_opt ty_args 0), List.hd args))
  | "Unsafe.put" ->
      call 2 (fun args -> Trm.Put (List.nth args 0, List.nth args 1))
  | "Unsafe.abort" ->
      call ~ty_params:1 1 (fun args ->
        Trm.Abort (Option.map typ (List.nth_opt ty_args 0), List.hd args))
  | "Unsafe.cast" ->
      call ~ty_params:1 1 (fun args ->
        Trm.Cast (Option.map typ (List.nth_opt ty_args 0), List.hd args))
  | _ ->
      if String.starts_with ~prefix:"Unsafe." name
      then fail "E0207" ("Unknown operator: " ^ name)
      else None

(* The body of let extern f(x: int)(y: float)..: int = "name": the C
  function of that name on the parameters. As with the operators of Unsafe,
  nothing checks that the function takes and returns that. A parameter ()
  passes nothing. *)
let extern_call (def: string) (symbol: string) (s: Trm.def_sig) : Trm.term =
  let fail msg = fail "E0603" ("extern " ^ def ^ ": " ^ msg) in
  let is_int = function MT.Ext Int -> true | _ -> false in
  let is_float = function MT.Ext Float -> true | _ -> false in
  let is_unit = function
      MT.Sgn (p, []) -> Path.equal p Prim.unit_sym | _ -> false in
  let letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_' in
  let digit c = c >= '0' && c <= '9' in
  if symbol = "" || not (letter symbol.[0])
     || not (String.for_all (fun c -> letter c || digit c) symbol) then
    fail ("\"" ^ symbol ^ "\" is not the name of a C function");
  let passed = List.filter (fun (_, ty) -> not (is_unit ty)) s.term_params in
  let (floats, ints) = List.partition (fun (_, ty) -> is_float ty) passed in
  if not (List.for_all (fun (_, ty) -> is_int ty) ints) then
    fail "a parameter is an int, a float, or ()";
  let result = match s.return_type with
      MT.Ext ((Int | Float) as t) -> t
    | _ -> fail "the result is an int or a float" in
  if List.length ints > 8 then fail "more than 8 ints";
  if List.length floats > 8 then fail "more than 8 floats";
  Trm.Extern ({ symbol; result }, List.map (fun (x, _) -> Trm.Var x) passed)

(* A term of a type as functions of its first parameters that call it. The
  functions are of the kinds that the type says, whatever those of t are. *)
let rec eta (tys: int) (tms: int) (t: Trm.term) (ty: MT.typ) : Trm.term =
  match ty with
    MT.Forall (x, k, body) when tys > 0 ->
      let x' = Ident.mk (Ident.name x) in
      Trm.All ((x', k), eta (tys - 1) tms (Trm.Ins (t, MT.TVar x'))
        (MT.apply_fresh_subst (Ident.add x (MT.TVar x') Ident.emptytbl) body))
  | _ ->
      (match MT.as_arrow ty with
        Some (u, dom, cod) when tms > 0 ->
          let x = Ident.mk "x" in
          Trm.Lam (u, x, Some dom,
            eta 0 (tms - 1) (Trm.App (t, Trm.Var x)) cod)
      | _ -> t)

(* The place of the name that a call or a pattern starts with *)
let head_span (span: span) (name: string) : span =
  { span with D.last =
      { span.first with D.column = span.first.column + String.length name } }

(* A term with its place. A let and a function are at the variables they
  bind: what the checker reports for them is about those. *)
let rec term_of_ast (ctx: conv_ctx) (trm: ast) : Trm.term =
  D.located trm.span (fun () ->
    match trm.node with
      AST_Let _ | AST_Lam _ -> node_of_ast ctx trm
    | _ -> Trm.At (trm.span, node_of_ast ctx trm))

and node_of_ast (ctx: conv_ctx) (trm: ast) : Trm.term =
  (* What stands for the term is where the term is *)
  let re node = { trm with node } in
  match trm.node with
    AST_Unit -> Trm.Ctor (Prim.unit_sym, Prim.the_unit_sym, [], [])
  | AST_Lit v -> Trm.Lit v

  (* "ab" is Str.set(Str.set(Str.make(2)(0))(0)(97))(1)(98), for the module
    that Str names where the literal stands *)
  | AST_String s ->
      let member x =
        match (try lookup_term_symbol ctx ("Str." ^ x) with D.Error _ -> None) with
          Some path -> Trm.Sym path
        | None ->
            fail "E0604" ("A string literal needs the module Str and its " ^ x)
      in
      let call f args = List.fold_left (fun t arg -> Trm.App (t, arg)) f args in
      let int n = Trm.Lit (IntVal (Int64.of_int n)) in
      let zeros = call (member "make") [int (String.length s); int 0] in
      fst (String.fold_left (fun (str, i) c ->
        (call (member "set") [str; int i; int (Char.code c)], i + 1)
      ) (zeros, 0) s)
  
  | AST_Binop (op, t1, t2) ->
      Trm.Binop (op, term_of_ast ctx t1, term_of_ast ctx t2)
  
  | AST_Unop (op, t) ->
      Trm.Unop (op, term_of_ast ctx t)
  
  | AST_If (c, t, u) ->
      Trm.If (term_of_ast ctx c, term_of_ast ctx t, term_of_ast ctx u)
  
  | AST_Var x ->
      (* First try term variable *)
      (match unsafe_operator (term_of_ast ctx) (typ_of_ast ctx) x [] [] with
        Some t -> t | None ->
      match lookup_term_var ctx x with
        Some id -> Trm.Var id
      | None ->
          (* Then try term symbol (top-level def) *)
          (match lookup_term_symbol ctx x with
            Some path -> Trm.Sym path
          | None ->
              (* Then try as a nullary constructor/destructor *)
              (match lookup_xtor_symbol ctx x with
                Some (dec_path, xtor, Data) -> Trm.Ctor (dec_path, xtor.name, [], [])
              | Some (dec_path, xtor, Codata) -> Trm.Dtor (dec_path, xtor.name, [], [])
              | None -> unbound_name ctx x)))
  
  | AST_App _ | AST_Ins _ ->
      (* Collect all nested apps and ins to handle xtor applications correctly *)
      let head, ty_args, tm_args = collect_apps trm in
      (match head.node with
        AST_Var x ->
          (* Check if head is a term variable - regular application *)
          (match unsafe_operator (term_of_ast ctx) (typ_of_ast ctx) x ty_args
              tm_args with
            Some t -> t | None ->
          match lookup_term_var ctx x with
            Some id ->
              let base = Trm.Var id in
              let with_types = List.fold_left (fun acc ty ->
                Trm.Ins (acc, typ_of_ast ctx ty)
              ) base ty_args in
              List.fold_left (fun acc tm ->
                Trm.App (acc, term_of_ast ctx tm)
              ) with_types tm_args
          | None ->
              (* Check if head is a term symbol (function) *)
              (match lookup_term_symbol ctx x with
                Some path ->
                  let base = Trm.Sym path in
                  let with_types = List.fold_left (fun acc ty ->
                    Trm.Ins (acc, typ_of_ast ctx ty)
                  ) base ty_args in
                  List.fold_left (fun acc tm ->
                    Trm.App (acc, term_of_ast ctx tm)
                  ) with_types tm_args
              | None ->
                  (* Check if head is a constructor/destructor *)
                  (match lookup_xtor_symbol ctx x with
                    Some (dec_path, xtor, ds) ->
                      let ty_args' = List.map (typ_of_ast ctx) ty_args in
                      let tm_args' = List.map (term_of_ast ctx) tm_args in
                      (match ds with
                        Data -> Trm.Ctor (dec_path, xtor.name, ty_args', tm_args')
                      | Codata -> Trm.Dtor (dec_path, xtor.name, ty_args', tm_args'))
                  | None -> unbound_name ~span:head.span ctx x)))
      | _ ->
          (* General case: head is not a simple variable *)
          let base = term_of_ast ctx head in
          let with_types = List.fold_left (fun acc ty ->
            Trm.Ins (acc, typ_of_ast ctx ty)
          ) base ty_args in
          List.fold_left (fun acc tm ->
            Trm.App (acc, term_of_ast ctx tm)
          ) with_types tm_args)
  
  | AST_Lam (u, ty_args, tm_args, body) ->
      (* Process type args into nested All, then term args into nested Lam *)
      let rec process_ty_args ctx_ty = function
          [] -> process_tm_args ctx_ty tm_args
        | (x, k_opt) :: rest ->
            let k = match k_opt with Some k -> kind_of_ast_ctx ctx_ty k | None -> default_kind in
            let x_id = Ident.mk x in
            let ctx_ty' = add_type_var ctx_ty x x_id in
            Trm.All ((x_id, k), process_ty_args ctx_ty' rest)
      and process_tm_args ctx_tm = function
          [] -> term_of_ast ctx_tm body
        | ((x: binder), ty_opt) :: rest ->
            let x_id = Ident.mk x.node in
            let ty_opt' = Option.map (typ_of_ast ctx_tm) ty_opt in
            let ctx_tm' = add_term_var ctx_tm x.node x_id in
            Trm.At (x.span,
              Trm.Lam (u, x_id, ty_opt', process_tm_args ctx_tm' rest))
      in
      process_ty_args ctx ty_args
  
  (* let x = f(&y) in u is let (x, y) = f(y) in u: the call gives y back *)
  | AST_Let (x, ty_opt, t, u) ->
      (match lent_call "let" trm x ty_opt t u with
        None ->
          let t' = term_of_ast ctx t in
          let ty_opt' = Option.map (typ_of_ast ctx) ty_opt in
          let x_id = Ident.mk x.node in
          let ctx' = add_term_var ctx x.node x_id in
          Trm.At (x.span, Trm.Let (x_id, ty_opt', t', term_of_ast ctx' u))
      | Some (call, vars, u) ->
          term_of_ast ctx (re (AST_LetPair (vars, call, u))))

  (* The constructor of the type of such values, at the types of M and on
    its values. A value with parameters is passed as a function that calls
    it: -> and -o are as the signature has them, not as M does. *)
  | AST_Pack (m, package) ->
      let (p, dec, at) = package_at ctx package in
      let xtor = List.hd dec.xtors in
      let missing what x =
        fail "E0524" ("(module " ^ m ^ ": " ^ p.signature ^ "): the module " ^
          m ^ " has no " ^ what ^ " " ^ x) in
      let types = List.map (fun (id, _) ->
        let x = m ^ "." ^ Ident.name id in
        if not (StringMap.mem x ctx.local_types)
           && type_of_name ctx x [] = None then missing "type" (Ident.name id);
        (id, typ_of_ast ctx { node = AST_TyVar x; span = trm.span })) p.abstract in
      let type_args = List.map (fun (v, _) ->
        List.find_map (fun (id, ty) ->
          if Ident.name id = Ident.name v then Some ty else None) types
        |> Option.get) (xtor.quantified @ xtor.existentials) in
      let field (x, (s: Trm.def_sig), ty) =
        let name = m ^ "." ^ x in
        if lookup_term_var ctx name = None
           && lookup_term_symbol ctx name = None then missing "value" x;
        eta (List.length s.type_params) (List.length s.term_params)
          (term_of_ast ctx (re (AST_Var name)))
          (Typing.expand (Typing.manifest_in ctx.env)
            (package_typ p types ty)) in
      let packed =
        Trm.Ctor (dec.name, xtor.name, type_args, List.map field p.values) in
      (* The types of M are those that the package is said to be at *)
      if at = [] then packed
      else
        let v = Ident.mk m in
        Trm.Let (v, Some (MT.Sgn (dec.name, at)), packed, Trm.Var v)

  (* A match on that constructor. X.t is the type variable that the match
    binds, which the match knows where the package is at a type; X.x is
    the variable for that value. *)
  | AST_Unpack (x, t, package, body) ->
      let (p, dec, at) = package_at ctx package in
      let xtor = List.hd dec.xtors in
      let params = xtor.quantified @ xtor.existentials in
      let prefix = x ^ "." in
      let ty_ids = List.map (fun (v, _) -> Ident.mk (Ident.name v)) params in
      let types = List.map (fun (id, _) ->
        (id, MT.TVar (List.find (fun v ->
          Ident.name v = Ident.name id) ty_ids))) p.abstract in
      let local id args =
        Typing.expand (Typing.manifest_in ctx.env)
          (package_typ p types (MT.Sgn (Path.of_ident id, args))) in
      let tm_ids = List.map (fun (name, _, _) -> Ident.mk name) p.values in
      (* An earlier module of the name is out of scope with all it has *)
      let outside name _ = not (String.starts_with ~prefix name) in
      let ctx' =
        { ctx with
          local_modules = (x, p) :: ctx.local_modules
        ; local_types = List.fold_left (fun types id ->
            StringMap.add (prefix ^ Ident.name id) (local id) types
          ) (StringMap.filter outside ctx.local_types)
            (List.map fst p.abstract @ List.map fst p.manifest)
        ; term_vars = List.fold_left2 (fun vars (name, _, _) id ->
            StringMap.add (prefix ^ name) id vars
          ) (StringMap.filter outside ctx.term_vars) p.values tm_ids
        } in
      let v = Ident.mk x in
      Trm.Let (v, Some (MT.Sgn (dec.name, at)), term_of_ast ctx t,
        Trm.Match (Trm.Var v,
          [(xtor.name, ty_ids, tm_ids, term_of_ast ctx' body)]))

  | AST_Lent y ->
      fail "E0607" ("&" ^ y ^ " is an argument of the call on the right of a let \
        or a let!: let x = f(&" ^ y ^ ") in ..")

  (* The module has to be in scope *)
  | AST_Do (m, t) ->
      if not (List.mem_assoc m ctx.local_modules) then
        ignore (module_path ctx m);
      term_of_ast { ctx with monad = Some m } t

  (* M.bind(t)(fun x => u). let! x = f(&y) in u is let! (x, y) = f(y) in u,
    as for a let. *)
  | AST_LetBang (x, ty_opt, t, u) ->
      (match lent_call "let!" trm x ty_opt t u with
        Some (call, vars, u) ->
          term_of_ast ctx (re (AST_LetBangPair (x.span, vars, call, u)))
      | None ->
          let (bind, declared) = monad_member ctx "let!" "bind" in
          let t' = term_of_ast ctx t in
          let ty_opt' = Option.map (typ_of_ast ctx) ty_opt in
          let x_id = Ident.mk x.node in
          let u' = term_of_ast (add_term_var ctx x.node x_id) u in
          Trm.App (Trm.App (bind, t'),
            Trm.At (x.span,
              Trm.Lam (continuation_use declared, x_id, ty_opt', u'))))

  (* M.return(t) *)
  | AST_ReturnBang t ->
      Trm.App (fst (monad_member ctx "return!" "return"), term_of_ast ctx t)

  | AST_LetBangMatch (t, clause) -> bind_match ctx t clause

  | AST_LetBangPair (pattern, vars, t, u) ->
      bind_match ctx t (pair_clause ctx pattern vars u)
  
  | AST_Match (t, clauses) ->
      let t' = term_of_ast ctx t in
      let clauses' = List.map (branch_of_clause ctx) clauses in
      Trm.Match (t', clauses')

  | AST_LetPair (vars, t, u) ->
      let clause = pair_clause ctx trm.span vars u in
      Trm.Match (term_of_ast ctx t, [branch_of_clause ctx clause])

  (* (t, u) is make(t)(u), for the constructor that let (x, y) takes apart *)
  | AST_Tuple [t; u] ->
      let (dec_path, xtor, _) =
        Option.get (lookup_xtor_symbol ctx (pair_xtor ctx "(t, u)")) in
      Trm.Ctor (dec_path, xtor.name, [],
        [term_of_ast ctx t; term_of_ast ctx u])

  | AST_Tuple _ -> fail "E0610" "(t, u) is a pair: it has two parts"
  
  | AST_New (ty_opt, clauses) ->
      let ty_opt' = Option.map (typ_of_ast ctx) ty_opt in
      let clauses' = List.map (branch_of_clause ctx) clauses in
      Trm.New (ty_opt', clauses')
  
  | AST_Xtor (name, ty_args, tm_args) ->
      (* First check if it's a local term variable *)
      (match unsafe_operator (term_of_ast ctx) (typ_of_ast ctx) name ty_args
          tm_args with
        Some t -> t | None ->
      match lookup_term_var ctx name with
        Some id ->
          (* Local variable with type/term applications *)
          let base = Trm.Var id in
          let with_types = List.fold_left (fun acc ty ->
            Trm.Ins (acc, typ_of_ast ctx ty)
          ) base ty_args in
          List.fold_left (fun acc tm ->
            Trm.App (acc, term_of_ast ctx tm)
          ) with_types tm_args
      | None ->
          (* Then check if it's a term symbol (top-level function call) *)
          (match lookup_term_symbol ctx name with
            Some path ->
              (* Function call: convert to nested Ins and App *)
              let base = Trm.Sym path in
              let with_types = List.fold_left (fun acc ty ->
                Trm.Ins (acc, typ_of_ast ctx ty)
              ) base ty_args in
              List.fold_left (fun acc tm ->
                Trm.App (acc, term_of_ast ctx tm)
              ) with_types tm_args
          | None ->
              (* Constructor or destructor *)
              (match lookup_xtor_symbol ctx name with
                Some (dec_path, xtor, ds) ->
                  (* Apply type arguments to instantiate xtor's universal params.
                    xtor.quantified are the universals, ty_args are the instantiations. *)
                  let ty_args' = List.map (typ_of_ast ctx) ty_args in
                  let args' = List.map (term_of_ast ctx) tm_args in
                  (match ds with
                    Data -> Trm.Ctor (dec_path, xtor.name, ty_args', args')
                  | Codata -> Trm.Dtor (dec_path, xtor.name, ty_args', args'))
              | None -> unbound_name ~span:(head_span trm.span name) ctx name)))

  (* ===== DESTINATION PRIMITIVES ===== *)

  | AST_Alloc ty ->
      Trm.Alloc (typ_of_ast ctx ty)

  | AST_Fill (d, t) ->
      Trm.Fill (term_of_ast ctx d, term_of_ast ctx t)

  | AST_Unfold (dvars, d, (ctor_ast, ty_args), body) ->
      (* ctor_ast should be AST_Var "ctor_name" *)
      let ctor_name = match ctor_ast.node with
          AST_Var name -> name
        | _ -> failwith "Unfold constructor must be an identifier"
      in
      (* Look up the constructor to get the dec_path *)
      let (dec_path, xtor, ds) = match lookup_xtor_symbol ctx ctor_name with
          Some x -> x
        | None -> unbound_xtor ~span:ctor_ast.span ctx "an unfold" ctor_name
      in
      let _ = ds in  (* constructors are Data, but we don't need to check here *)
      let ty_args' = List.map (typ_of_ast ctx) ty_args in
      let dvars' = List.map Ident.mk dvars in
      (* Bind destination variables in the body context *)
      let ctx' = List.fold_left (fun ctx (name, id) ->
        add_term_var ctx name id
      ) ctx (List.combine dvars dvars') in
      Trm.Unfold (dvars', term_of_ast ctx d, (dec_path, xtor.name, ty_args'), term_of_ast ctx' body)

  | AST_Update (t, d, u) ->
      let d_id = Ident.mk d in
      let ctx' = add_term_var ctx d d_id in
      Trm.Update (term_of_ast ctx t, d_id, term_of_ast ctx' u)

  | AST_Compose (t, u) ->
      Trm.Compose (term_of_ast ctx t, term_of_ast ctx u)

  | AST_Finalize t ->
      Trm.Finalize (term_of_ast ctx t)

  | AST_Extern _ -> failwith "extern: only as the body of a definition"

(* The clause make(x)(y) => u of let (x, y) = t in u *)
and pair_clause (ctx: conv_ctx) (pattern: span) (vars: string list) (u: ast)
    : ast_clause =
  if List.length vars <> 2 then
    fail "E0610" "let (x, y) = t in u names the two parts of a pair";
  (pattern, pair_xtor ctx "let (x, y) = t in u", [], vars, u)

(* The constructor of pairs: the make of the module Tuple, or else a
  constructor make in scope: inside that module, and in a program that
  has its own *)
and pair_xtor (ctx: conv_ctx) (form: string) : string =
  let known c =
    Option.is_some (try lookup_xtor_symbol ctx c with D.Error _ -> None) in
  match List.find_opt known ["Tuple.make"; "make"] with
    Some c -> c
  | None ->
      fail "E0611" (form ^ " needs the constructor make of the module Tuple")

(* M.bind(t)(fun v => match v with { clause }): v is no name of the source *)
and bind_match (ctx: conv_ctx) (t: ast) (clause: ast_clause) : Trm.term =
  let (bind, declared) = monad_member ctx "let!" "bind" in
  let t' = term_of_ast ctx t in
  let (pattern, _, _, _, _) = clause in
  let v = Ident.mk "bound" in
  Trm.App (Trm.App (bind, t'),
    Trm.At (pattern,
      Trm.Lam (continuation_use declared, v, None,
        Trm.Match (Trm.Var v, [branch_of_clause ctx clause]))))

and branch_of_clause
    (ctx: conv_ctx) (pattern, xtor_name, ty_binders, tm_binders, body) : Trm.branch =
  (* Look up the xtor *)
  let (_dec_path, xtor, _ds) =
    match lookup_xtor_symbol ctx xtor_name with
      Some x -> x
    | None ->
        unbound_xtor ~span:(head_span pattern xtor_name) ctx "a pattern"
          xtor_name
  in
  
  (* Bind type variables and collect their ids *)
  let ty_ids, ctx =
    List.fold_left (fun (ids, ctx) x ->
      match lookup_type_var ctx x with
        Some id -> (id :: ids, ctx)  (* Already in scope *)
      | None -> 
          let x_id = Ident.mk x in
          (x_id :: ids, add_type_var ctx x x_id)
    ) ([], ctx) ty_binders
  in
  let ty_ids = List.rev ty_ids in
  
  (* Bind term variables *)
  let tm_ids, ctx =
    List.fold_left (fun (ids, ctx) x ->
      let x_id = Ident.mk x in
      (x_id :: ids, add_term_var ctx x x_id)
    ) ([], ctx) tm_binders
  in
  let tm_ids = List.rev tm_ids in
  
  let body' = term_of_ast ctx body in
  (xtor.name, ty_ids, tm_ids, Trm.At (pattern, body'))

(* ===== TOP-LEVEL CONVERSION ===== *)

(* Collect term symbols before processing definitions *)
let collect_term_symbols (ctx: conv_ctx) (names: string list) : conv_ctx =
  List.fold_left (fun ctx name ->
    add_term_symbol ctx name (Path.of_string name)
  ) ctx names

(* What a definition declares, and the context with its parameters in scope *)
let interface_of_ast (ctx: conv_ctx) (spec: ast_val_spec)
    : Trm.def_sig * conv_ctx =
  let type_args, ctx = type_params_of_ast ctx spec.type_args in
  
  (* Process term args *)
  let term_args, ctx =
    List.fold_left (fun (acc, ctx) (x, ty) ->
      let x_id = Ident.mk x in
      let ty' = typ_of_ast ctx ty in
      ((x_id, ty') :: acc, add_term_var ctx x x_id)
    ) ([], ctx) spec.term_args
  in
  let term_args = List.rev term_args in
  
  let return_type = typ_of_ast ctx spec.return_type in
  ({ Trm.type_params = type_args
   ; term_params = term_args
   ; return_type = return_type
   }, ctx)

(* Convert a term definition. What is wrong with its body is reported when
  the definition is checked: what it declares is known, so the others are
  converted and checked all the same. *)
let term_def_of_ast (ctx: conv_ctx) (def: ast_term_def) : Trm.term_def =
  let shown = String.concat "." (ctx.scope @ [def.name]) in
  let report d = D.within shown (D.locate def.name_span d) in
  let path = match lookup_term_symbol ctx def.name with
      Some p -> p
    | None -> failwith ("Term symbol not found: " ^ def.name)
  in
  let (s, ctx) =
    try interface_of_ast ctx (spec_of_def def)
    with D.Error ds -> raise (D.Error (List.map report ds)) in
  let body =
    try
      match def.body.node with
        AST_Extern symbol ->
          D.located def.body.span (fun () -> extern_call def.name symbol s)
      | _ -> term_of_ast ctx def.body
    with D.Error (d :: _) -> Trm.Invalid (report d) in
  
  { Trm.name = path
  ; type_params = s.type_params
  ; term_params = s.term_params
  ; return_type = s.return_type
  ; body = body
  ; origin = Some
      { shown; name_at = def.name_span
      ; params_at = List.map2 (fun (x, _) ((_, ty): string * ast_typ) ->
          (x, ty.span)) s.term_params def.term_args
      ; result_at = def.return_type.span }
  }

(* The identifier that a type or definition of a structure is bound to *)
let binder (path: Path.t) : Ident.t =
  match Path.as_ident path with
    Some id -> id
  | None -> failwith ("Not a name: " ^ Path.name path)

(* The declaration of the type of modules as values, as a structure has it *)
let package_decl (dec: MT.dec) : Ident.t * Mod.type_decl =
  (binder dec.name, { Mod.kind = Declared dec; manifest = None })

(* An environment with those types as far as they were mentioned: their
  declarations are laid out only when the rest of the structure is known *)
let add_packages (ctx: conv_ctx) (env: Env.t) : Env.t =
  List.fold_left (fun env (_, p) ->
    if not (Lazy.is_val p) then env
    else
      List.fold_left (fun env (_, dec) ->
        let (id, decl) = package_decl dec in Env.add_type id decl env
      ) env !((Lazy.force p).decs)
  ) env ctx.packages

(* What a signature is as the type of values, where it is defined *)
let make_package (ctx: conv_ctx) (name: string) (mty: Mod.mod_type)
    : package =
  let fail why =
    fail "E0522"
      ("The signature " ^ name ^ " is not the type of a value: " ^ why) in
  let specs = match mty with
      Mod.Signature specs -> specs
    | Mod.Functor_type _ -> fail "it is the signature of a functor" in
  let env = Env.add_signature specs (add_packages ctx ctx.env) in
  List.fold_right (fun spec p ->
    match spec with
      Mod.Type_sig (id, { Mod.manifest = Some def; _ }) ->
        { p with manifest = (id, def) :: p.manifest }
    | Mod.Type_sig (id, { Mod.kind = Abstract { params; usage }; _ }) ->
        let kind = List.fold_right (fun k result -> MT.Arrow (k, result))
          params (MT.Base (Typ usage)) in
        { p with abstract = (id, kind) :: p.abstract }
    | Mod.Type_sig (id, { Mod.kind = Declared _; _ }) ->
        fail ("it declares the type " ^ Ident.name id)
    | Mod.Value_sig (id, (v: Melcore.Module_lang.Lang.val_type)) ->
        { p with values =
            (Ident.name id, v.interface, Typing.mention env v.interface)
            :: p.values }
    | Mod.Module_sig (id, _) -> fail ("it has the module " ^ Ident.name id)
  ) specs
    { signature = name; abstract = []; manifest = []; values = []
    ; decs = ref [] }

(* The types and names of definitions of a group in scope: they see each
  other and what is in scope already *)
let scope_group (ctx: conv_ctx) (tdefs: ast_type_def list)
    (names: string list) : conv_ctx =
  (* Phase 1: collect type symbols *)
  let ctx = collect_type_symbols ctx tdefs in
  (* Phase 2: collect term symbols: definitions call each other, and types
    call definitions *)
  let ctx = collect_term_symbols ctx names in
  (* Phase 3: build signatures with xtors *)
  build_signatures ctx tdefs

(* The types of a group as the module language declares them, in source
  order. An alias is a manifest type. *)
let type_decls (ctx: conv_ctx) (tdefs: ast_type_def list)
    : (Ident.t * Mod.type_decl) list =
  let symbol name =
    match lookup_type_symbol ctx name with
      Some (path, _, lazy_sgn) -> (binder path, Lazy.force lazy_sgn)
    | None -> failwith ("Type symbol not found: " ^ name)
  in
  let declared = List.filter_map (function
      AST_TyAlias _ -> None
    | AST_TyData dec | AST_TyCode dec ->
        let (id, sgn) = symbol dec.name in
        Some (id, { Mod.kind = Declared sgn; manifest = None })
    | AST_TyAbstract (name, usage, _) ->
        let (id, sgn) = symbol name in
        Some (id,
          { Mod.kind = Abstract { params = sgn.param_kinds; usage }
          ; manifest = None })
  ) tdefs in
  (* The usage of an alias depends on the types that it mentions. An alias
    of the group that it names without all its arguments is declared first:
    none mentions itself. *)
  let env = Env.add_signature
    (List.map (fun (id, decl) -> Mod.Type_sig (id, decl)) declared) ctx.env in
  let rec declare (env, aliases) name =
    match lookup_type_alias ctx name with
      Some (params, body, path) when not (List.mem_assoc name aliases) ->
        let (env, aliases) = List.fold_left declare (env, aliases)
          (free_names (List.map fst params) body) in
        let (params, ctx) = type_params_of_ast ctx params in
        let def = { Melcore.Module_lang.Lang.params; body = typ_of_ast ctx body } in
        (* The body can be the first mention of the type of a package *)
        let kind = Typing.deftype_kind (add_packages ctx env) def in
        let decl = { Mod.kind; manifest = Some def } in
        (Env.add_signature [Mod.Type_sig (binder path, decl)] env,
         (name, (binder path, decl)) :: aliases)
    | _ -> (env, aliases)
  in
  let (_, aliases) = List.fold_left (fun acc tdef ->
    match tdef with
      AST_TyAlias (name, _, _) -> declare acc name
    | _ -> acc) (env, []) tdefs in
  let rec go declared tdefs =
    match tdefs, declared with
      [], _ -> []
    | AST_TyAlias (name, _, _) :: rest, _ ->
        List.assoc name aliases :: go declared rest
    | _ :: rest, decl :: declared -> decl :: go declared rest
    | _ :: _, [] -> failwith "A type of the group has no declaration"
  in
  go declared tdefs

(* The types and definitions of a group. Also gives the context that has
  them in scope. *)
let group_of_ast (ctx: conv_ctx) (defs: ast_defs)
    : conv_ctx * (Ident.t * Mod.type_decl) list * Trm.term_def list =
  let tdefs = type_defs defs in
  let names = List.map (fun (def: ast_term_def) -> def.name) (term_defs defs) in
  let ctx = scope_group ctx tdefs names in
  let term_defs = List.map (term_def_of_ast ctx) (term_defs defs) in
  (ctx, type_decls ctx tdefs, term_defs)

let add_module (ctx: conv_ctx) (name: string) (id: Ident.t)
    (mty: Mod.mod_type) (aliases: (Path.t * Path.t) list) : conv_ctx =
  { ctx with
    modules = StringMap.add name (Path.of_ident id) ctx.modules
  ; aliases = List.fold_left (fun sub (from, target) ->
      Path.add_alias from target sub) ctx.aliases aliases
  ; env = Env.add_module id mty ctx.env
  }

(* A type of a declaration of the module language is in scope under a name *)
let add_declared_type (ctx: conv_ctx) (name: string) (path: Path.t)
    (decl: Mod.type_decl) : conv_ctx =
  let (sort, dec) = match decl.kind with
      Declared dec -> (dec.data_sort, dec)
    | Abstract { params; usage } ->
        (Data, Typing.abstract_dec path params usage) in
  add_type_symbol ctx name path sort (Lazy.from_val dec)

(* What a group declares is in the environment for what comes after it. An
  alias is from then on the manifest type of its definition: the names in
  its body mean what they meant in the group, whatever is in scope later. *)
let declare_group (ctx: conv_ctx) (sg: Mod.signature) : conv_ctx =
  let ctx = { ctx with env = Env.add_signature sg ctx.env } in
  List.fold_left (fun ctx spec ->
    match spec with
      Mod.Type_sig (id, ({ manifest = Some _; _ } as decl)) ->
        add_declared_type ctx (Ident.name id) (Path.of_ident id) decl
    | Mod.Type_sig _ | Mod.Value_sig _ | Mod.Module_sig _ -> ctx
  ) ctx sg

(* The components of a module are in scope under their own names. A module
  that is not a structure has none. *)
let open_module (ctx: conv_ctx) (name: string) : conv_ctx =
  let m = module_path ctx name in
  List.fold_left (fun ctx (x, binding) ->
    let path = Path.access m x in
    match binding with
      Env.Value _ -> add_term_symbol ctx x path
    | Env.Module _ -> { ctx with modules = StringMap.add x path ctx.modules }
    | Env.Type decl ->
        let ctx = add_declared_type ctx x path decl in
        (* As through a path, xtors are those of the types it declares *)
        (match decl with
          { Mod.kind = Declared dec; manifest = None } ->
            List.fold_left (fun ctx (xtor: MT.xtor) ->
              add_xtor_symbol ctx (Path.basename xtor.name) dec.name xtor
                dec.data_sort
            ) ctx dec.xtors
        | _ -> ctx)
  ) ctx (Env.find_components m ctx.env)

(* The items up to the next one that is not a type or a definition: they
  form a group *)
let rec split_group (items: ast_defs) : ast_defs * ast_defs =
  match items with
    [] -> ([], items)
  | item :: rest ->
      (match item.node with
        AST_Module _ | AST_Signature _ | AST_Open _ | AST_Include _ ->
          ([], items)
      | AST_Type _ | AST_Term _ ->
          let (group, rest) = split_group rest in (item :: group, rest))

(* The specifications up to the next module: they form a group *)
let rec split_specs (specs: ast_spec list) : ast_spec list * ast_spec list =
  match specs with
    [] | AST_SpecModule _ :: _ -> ([], specs)
  | spec :: rest ->
      let (group, rest) = split_specs rest in (spec :: group, rest)

let rec modtype_of_ast (ctx: conv_ctx) (s: ast_modtype) : Mod.mod_type =
  match s with
    AST_SigName name ->
      (match StringMap.find_opt name ctx.signatures with
        Some mty -> mty
      | None ->
          fail "E0206" ?help:(D.did_you_mean name (names ctx.signatures))
            ("Unbound signature: " ^ name))
  | AST_Sig specs -> Mod.Signature (signature_of_ast ctx specs)
  | AST_FunctorType (x, s, result) ->
      let param = modtype_of_ast ctx s in
      let id = Ident.mk x in
      Mod.Functor_type (id, param,
        modtype_of_ast (add_module ctx x id param []) result)

(* A signature. A module is in scope after its specification. *)
and signature_of_ast (ctx: conv_ctx) (specs: ast_spec list) : Mod.signature =
  match specs with
    [] -> []
  | AST_SpecModule (name, s) :: rest ->
      let mty = modtype_of_ast ctx s in
      let id = Ident.mk name in
      Mod.Module_sig (id, mty)
      :: signature_of_ast (add_module ctx name id mty []) rest
  | _ ->
      let (group, rest) = split_specs specs in
      let tdefs = List.filter_map (function
          AST_SpecType td -> Some td | _ -> None) group in
      let vals = List.filter_map (function
          AST_SpecVal v -> Some v | _ -> None) group in
      let ctx = scope_group ctx tdefs
        (List.map (fun (v: ast_val_spec) -> v.name) vals) in
      let value (v: ast_val_spec) =
        match lookup_term_symbol ctx v.name with
          Some path ->
            Mod.Value_sig (binder path,
              { interface = fst (interface_of_ast ctx v); definition = None })
        | None -> failwith ("Term symbol not found: " ^ v.name)
      in
      let sg =
        List.map (fun (id, decl) -> Mod.Type_sig (id, decl))
          (type_decls ctx tdefs)
        @ List.map value vals in
      sg @ signature_of_ast (declare_group ctx sg) rest

(* A structure whose items come in files, what it declares, and which of
  the modules in it stand for other modules. A module is in scope after its
  definition; inside it, all that is in scope around it. A file sees the
  files before it: no group goes on from one file into the next. What is
  wrong with an item that has no place of its own is at the item. *)
let rec structure_of_ast (ctx: conv_ctx) (files: ast_defs list)
    : Trm.term_def Mod.structure * Mod.signature * (Path.t * Path.t) list =
  match files with
    [] -> ([], [], [])
  | [] :: later -> structure_of_ast ctx later
  | (item :: rest) :: later ->
  let here f = D.located item.span f in
  match item.node with
    AST_Module (name, m) ->
      let id = Ident.mk name in
      ctx.places := (id, item.span) :: !(ctx.places);
      let (m', mty, aliases) = here (fun () ->
        module_of_ast { ctx with scope = ctx.scope @ [name] } id m) in
      let (rest_str, rest_sg, rest_aliases) =
        structure_of_ast (add_module ctx name id mty aliases) (rest :: later) in
      (Mod.Module_str (id, m') :: rest_str,
       Mod.Module_sig (id, mty) :: rest_sg,
       aliases @ rest_aliases)
  (* A named signature is not a component: it stands for its definition.
    The types of its modules as values are components, those that the rest
    of the structure mentions. *)
  | AST_Signature (name, s) ->
      let mty = here (fun () -> modtype_of_ast ctx s) in
      let package = lazy (make_package ctx name mty) in
      let (str, sg, aliases) = structure_of_ast
        { ctx with
          signatures = StringMap.add name mty ctx.signatures
        ; packages = (name, package) :: ctx.packages }
        (rest :: later) in
      let decls =
        if Lazy.is_val package then
          List.rev_map (fun (_, dec) -> package_decl dec)
            !((Lazy.force package).decs)
        else [] in
      (List.map (fun (id, decl) -> Mod.Type_str (id, decl)) decls @ str,
       List.map (fun (id, decl) -> Mod.Type_sig (id, decl)) decls @ sg,
       aliases)
  (* Nor are the names that open brings into scope *)
  | AST_Open name ->
      structure_of_ast (here (fun () -> open_module ctx name)) (rest :: later)
  (* The items of an included file are a file of their own *)
  | AST_Include (_, items) ->
      structure_of_ast ctx (items :: rest :: later)
  | AST_Type _ | AST_Term _ ->
      let (group, rest) = split_group (item :: rest) in
      let (ctx, types, defs) = here (fun () -> group_of_ast ctx group) in
      let values = List.map (fun (def: Trm.term_def) ->
        (binder def.name, def)) defs in
      (* The types are in the order of their items *)
      let type_items = List.filter (fun (item: ast_item) ->
        match item.node with AST_Type _ -> true | _ -> false) group in
      ctx.places :=
        List.map2 (fun (id, _) (item: ast_item) -> (id, item.span))
          types type_items
        @ List.filter_map (fun (id, (def: Trm.term_def)) ->
            Option.map (fun (o: Trm.origin) -> (id, o.name_at)) def.origin
          ) values
        @ !(ctx.places);
      let str =
        List.map (fun (id, decl) -> Mod.Type_str (id, decl)) types
        @ List.map (fun (id, def) -> Mod.Value_str (id, def)) values in
      let sg =
        List.map (fun (id, decl) -> Mod.Type_sig (id, decl)) types
        @ List.map (fun (id, def) ->
            Mod.Value_sig (id, Typing.valtype_of_term def)
          ) values in
      let (rest_str, rest_sg, aliases) =
        structure_of_ast (declare_group ctx sg) (rest :: later) in
      (str @ rest_str, sg @ rest_sg, aliases)

(* The module that id is bound to, what is known of it where it is in
  scope, and which modules reached through id stand for other modules *)
and module_of_ast (ctx: conv_ctx) (id: Ident.t) (m: ast_module)
    : Trm.term_def Mod.mod_term * Mod.mod_type * (Path.t * Path.t) list =
  match m with
    AST_Struct items ->
      let (str, sg, aliases) = structure_of_ast ctx [items] in
      (* Outside, the members are reached through id *)
      let members = List.fold_left (fun sub spec ->
        let member = Mod.spec_ident spec in
        Path.add_subst member
          (Path.access (Path.of_ident id) (Ident.name member)) sub
      ) Path.none sg in
      (Mod.Structure str, Mod.Signature sg,
       List.map (fun (from, target) ->
         (Path.path from members, Path.path target members)) aliases)
  | AST_ModPath name ->
      let path = module_path ctx name in
      (match find_opt Env.find_module ctx path with
        Some mty ->
          (Mod.Longident path,
           Melcore.Module_lang.Mod_typing.strengthen_modtype path mty,
           [(Path.of_ident id, path)])
      | None -> fail "E0205" ("Unbound module: " ^ name))
  (* What the signature does not say is not known outside *)
  | AST_Seal (m, s) ->
      let mty = modtype_of_ast ctx s in
      let (m', _, _) = module_of_ast ctx id m in
      (Mod.Constraint (m', mty), mty, [])
  (* The parameter is in scope in the body, as a module of its signature *)
  | AST_Functor (x, s, body) ->
      let param_type = modtype_of_ast ctx s in
      let param = Ident.mk x in
      let (body', result, _) =
        module_of_ast (add_module ctx x param param_type []) id body in
      (Mod.Functor (param, param_type, body'),
       Mod.Functor_type (param, param_type, result), [])
  (* The result is what the functor declares, at the argument *)
  | AST_Apply (f, arg_name) ->
      let (f', f_type, _) = module_of_ast ctx id f in
      let arg = module_path ctx arg_name in
      if find_opt Env.find_module ctx arg = None then
        fail "E0205" ("Unbound module: " ^ arg_name);
      (match f_type with
        Mod.Functor_type (param, _, result) ->
          (Mod.Apply (f', Mod.Longident arg),
           Mod.subst_modtype (Path.add_subst param arg Path.none) result, [])
      | Mod.Signature _ ->
          fail "E0525" ("A module that is not a functor is applied to " ^
                    arg_name))

(** Main entry point: desugar a program, which is the structure that its
    files make up, in their order *)
let desugar (files: ast_defs list) : Melcore.Module_lang.program =
  let ctx = empty_ctx () in
  let (structure, _, _) = structure_of_ast ctx files in
  { structure; places = Ident.of_list !(ctx.places) }

(* Convert a single term with given definitions context *)
let desugar_term (defs: ast_defs) (trm: ast) : Trm.term =
  let (ctx, _, _) = group_of_ast (empty_ctx ()) defs in
  term_of_ast ctx trm
