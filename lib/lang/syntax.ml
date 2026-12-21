(**
  Module: Lang.Syntax
  Description: Abstract syntax of surface language.
  
  This module defines the abstract syntax of the surface language.
*)

(** Kinds in the surface language.
    - AST_KStar: the base kind "type"
    - AST_KArrow: arrow kinds k1 -> k2
    - AST_KApp: promoted data type applied to kind arguments, e.g. nat, vec(type)(nat)
    - AST_KBound: the kind of a type variable with a usage bound, {lin a: k}
*)
type ast_kind = 
    AST_KStar 
  | AST_KArrow of ast_kind * ast_kind
  | AST_KApp of string * ast_kind list
  | AST_KBound of Common.Uses.use * ast_kind

type span = Common.Diagnostic.span

(* A part of the source with its place *)
type 'a located = { node: 'a; span: span }

(* A name where it is bound *)
type binder = string located

type ast_typ = ast_typ_node located

and ast_typ_node =
    AST_TyVar of string
  | AST_TyApp of ast_typ * (ast_typ list)
  (* a -> b (Unr) or a -o b (Lin): the usage of the function values *)
  | AST_TyFun of Common.Uses.use * ast_typ * ast_typ
  | AST_TyAll of (string * ast_kind option) * ast_typ
  (* (module S): the modules of the signature S as values *)
  | AST_TyPackage of ast_package

(* S with type t = a with type u = b: a signature, and what some of its
  abstract types are *)
and ast_package = string * (string * ast_typ) list

type ast = ast_node located

and ast_node =
  (* () *)
    AST_Unit
  (* n, true, false *)
  | AST_Lit of Common.External.ext_value
  (* "text": a new string of the module Str with these bytes *)
  | AST_String of string
  (* t + u, t == u, t && u, ...: a builtin operator on two operands *)
  | AST_Binop of Common.External.binop * ast * ast
  (* not(t) *)
  | AST_Unop of Common.External.unop * ast
  (* if(c) then t else u *)
  | AST_If of ast * ast * ast
  (* x *)
  | AST_Var of string
  (* &x, in let y = f(&x) in u or the let! of it: the call gives x back
    next to its result *)
  | AST_Lent of string
  (* t(u) *)
  | AST_App of ast * ast
  (* t{ty} *)
  | AST_Ins of ast * ast_typ
  (* (fun {a: k} x (y: a) => t), or with =o for a one-shot function (Lin) *)
  | AST_Lam of Common.Uses.use * type_args * term_args * ast
  (* let x = t in u or let x: a = t in u *)
  | AST_Let of binder * (ast_typ option) * ast * ast
  (* (module M: S): the module M as a value *)
  | AST_Pack of string * ast_package
  (* let module X = (val t: S) in u: the module that the value t is *)
  | AST_Unpack of string * ast * ast_package * ast
  (* do M { t }: let! and return! in t are those of the module M *)
  | AST_Do of string * ast
  (* let! x = t in u or let! x: a = t in u, for M.bind(t)(fun x => u) *)
  | AST_LetBang of binder * (ast_typ option) * ast * ast
  (* return! t, for M.return(t) *)
  | AST_ReturnBang of ast
  (* let! c(x)(y) = t in u, for
    M.bind(t)(fun v => match v with { c(x)(y) => u }) *)
  | AST_LetBangMatch of ast * ast_clause
  (* let! (x, y) = t in u: the same for the two parts of a pair, with the
    place of (x, y) *)
  | AST_LetBangPair of span * (string list) * ast * ast
  (* match t with clauses *)
  | AST_Match of ast * (ast_clause list)
  (* let (x, y) = t in u: the two parts of a pair *)
  | AST_LetPair of (string list) * ast * ast
  (* (t, u): a pair *)
  | AST_Tuple of ast list
  (* new { clauses } *)
  | AST_New of (ast_typ option) * (ast_clause list)
  (* xtor{ai's}(ti's); type and term arguments *)
  | AST_Xtor of string * (ast_typ list) * (ast list)
  (* alloc{a}() *)
  | AST_Alloc of ast_typ
  (* fill(d)(t) *)
  | AST_Fill of ast * ast
  (* let (di) = d @ ctor{ai} in t *)
  (* Second paranthesis is ctor name, type arguments *)
  | AST_Unfold of (string list) * ast * (ast * (ast_typ list)) * ast
  (* update t with { (d) => u } *)
  | AST_Update of ast * string * ast
  (* compose(t)(u) *)
  | AST_Compose of ast * ast
  (* finalize(t) *)
  | AST_Finalize of ast
  (* "name", as the body of let extern f(x: int): int = "name": the C
    function of that name on the parameters *)
  | AST_Extern of string

and type_args = (string * (ast_kind option)) list
and term_args = (binder * (ast_typ option)) list

and ast_clause =
  (* xtor{ai's}(xi's) => t; the place of the pattern, type binders and term
    binders (as identifiers), and body *)
  span * string * (string list) * (string list) * ast

(* xtor: {a0: k0} ... {aM: kM} t0 -> .. -> tN *)
type ast_xtor =
  { name: string
  ; type_args: (string * ast_kind option) list
  ; term_args: ast_typ list
  }

type ast_type_dec =
  { name: string
  ; usage: Common.Uses.use
  ; kind: ast_kind
  ; clauses: ast_xtor list
  }

(*
  top-level type definition:
  alias:
    type t = ty
  data type:
    data t: k where { xtor1; ...; xtorN }
  code type:
    code t: k where { xtor1; ...; xtorN }
  abstract type, in a signature:
    type [lin|unr|era] t: k
*)
type ast_type_def =
    AST_TyAlias of string * type_args * ast_typ  (* type t(a: k, ...) = ty *)
  | AST_TyData of ast_type_dec
  | AST_TyCode of ast_type_dec
  | AST_TyAbstract of string * Common.Uses.use * ast_kind

(*
  what a definition declares, as a signature specifies it:
    val f {a0: k0} ... {aM: kM} (x0: t0) ... (xN: tN) : ty
*)
type ast_val_spec =
  { name: string
  ; name_span: span
  ; type_args: type_args
  ; term_args: (string * ast_typ) list
  ; return_type: ast_typ
  }

(*
  top-level term:
    let f {a0: k0} ... {aM: kM} (x0: t0) ... (xN: tN) : ty = t
  argument types and return type are mandatory
*)
type ast_term_def =
  { name: string
  ; name_span: span
  ; type_args: type_args
  ; term_args: (string * ast_typ) list
  ; return_type: ast_typ
  ; body: ast
  }

let spec_of_def (def: ast_term_def) : ast_val_spec =
  { name = def.name
  ; name_span = def.name_span
  ; type_args = def.type_args
  ; term_args = def.term_args
  ; return_type = def.return_type
  }

(* The binder {x}, {x: k}, {lin x} or {lin x: k} *)
let type_binder (u: Common.Uses.use) ((x, k_opt): string * ast_kind option)
    : string * ast_kind option =
  match u with
    Common.Uses.Unr -> (x, k_opt)
  | _ -> (x, Some (AST_KBound (u, Option.value k_opt ~default:AST_KStar)))

type ast_modtype =
  (* S *)
    AST_SigName of string
  (* sig specs end *)
  | AST_Sig of ast_spec list
  (* functor (X: s) -> s' *)
  | AST_FunctorType of string * ast_modtype * ast_modtype

and ast_spec =
    AST_SpecType of ast_type_def
  | AST_SpecVal of ast_val_spec
  (* module X: s *)
  | AST_SpecModule of string * ast_modtype

(*
  type t = ...
  
  let f {a0: k0} ... {aM: kM} (x0: t0) ... (xN: tN) : ty = t

  data td = ...

  let g {b0: k0} ... {bP: kP} (y0: s0) ... (yQ: sQ) : sy = u

  ...
*)
type ast_item = ast_item_node located

and ast_item_node =
    AST_Type of ast_type_def
  | AST_Term of ast_term_def
  (* module X = m *)
  | AST_Module of string * ast_module
  (* signature S = s *)
  | AST_Signature of string * ast_modtype
  (* open M: the components of M by their own names, in what follows *)
  | AST_Open of string
  (* include M: the items of the file m.mc stand in its place. The parser
    leaves them out; they are read from the file afterwards. *)
  | AST_Include of string * ast_item list

and ast_module =
  (* struct items end *)
    AST_Struct of ast_item list
  (* M or M.N: the module of that name *)
  | AST_ModPath of string
  (* m sealed with s; written module X: s = m *)
  | AST_Seal of ast_module * ast_modtype
  (* functor (X: s) => m *)
  | AST_Functor of string * ast_modtype * ast_module
  (* m(M): the argument is the name of a module *)
  | AST_Apply of ast_module * string

(* The items of a file, in source order *)
type ast_defs = ast_item list

let type_defs (defs: ast_defs) : ast_type_def list =
  List.filter_map (fun (item: ast_item) ->
    match item.node with AST_Type td -> Some td | _ -> None) defs

let term_defs (defs: ast_defs) : ast_term_def list =
  List.filter_map (fun (item: ast_item) ->
    match item.node with AST_Term tm -> Some tm | _ -> None) defs

(* ===== TO_STRING FUNCTIONS ===== *)

let ident n = "\n" ^ String.make (2 * n) ' '

let usage_to_string = function
    Common.Uses.Lin -> "lin " | Common.Uses.Era -> "era "
  | Common.Uses.Unr -> ""

(* Convert kind to string *)
let rec kind_to_string = function
    AST_KStar -> "type"
  | AST_KArrow (k1, k2) ->
    let k1_str =
      match k1 with
        AST_KStar | AST_KApp (_, []) -> kind_to_string k1
      | AST_KArrow _ | AST_KApp _ | AST_KBound _ ->
          "(" ^ kind_to_string k1 ^ ")"
    in
    k1_str ^ " -> " ^ kind_to_string k2
  | AST_KApp (name, []) -> name
  | AST_KApp (name, args) ->
    name ^ String.concat "" (List.map (fun k -> "(" ^ kind_to_string k ^ ")") args)
  | AST_KBound (u, k) -> usage_to_string u ^ kind_to_string k

(* A type variable where it is bound, as it is written *)
let type_arg_to_string (x, k_opt) =
  let (bound, k_opt) = match k_opt with
      Some (AST_KBound (u, AST_KStar)) -> (usage_to_string u, None)
    | Some (AST_KBound (u, k)) -> (usage_to_string u, Some k)
    | _ -> ("", k_opt) in
  match k_opt with
    None -> "{" ^ bound ^ x ^ "}"
  | Some k -> "{" ^ bound ^ x ^ ": " ^ kind_to_string k ^ "}"

(* Convert type to string *)
let rec typ_to_string (ty: ast_typ) =
  match ty.node with
    AST_TyVar x -> x
  | AST_TyApp (t, args) ->
    let t_str = typ_app_base_to_string t in
    let args_str = List.map (fun arg -> "(" ^ typ_to_string arg ^ ")") args in
    t_str ^ String.concat "" args_str
  | AST_TyFun (u, t1, t2) ->
    let t1_str = match t1.node with
        AST_TyFun _ -> "(" ^ typ_to_string t1 ^ ")"
      | _ -> typ_to_string t1
    in
    t1_str ^ (if u = Common.Uses.Lin then " -o " else " -> ") ^ typ_to_string t2
  | AST_TyAll (binder, t) ->
    type_arg_to_string binder ^ " " ^ typ_to_string t
  | AST_TyPackage p -> "(module " ^ package_to_string p ^ ")"

and package_to_string ((s, types): ast_package) =
  String.concat "" (s :: List.map (fun (t, ty) ->
    " with type " ^ t ^ " = " ^ typ_to_string ty) types)

and typ_app_base_to_string (t: ast_typ) =
  match t.node with
    AST_TyVar x -> x
  | AST_TyApp _ | AST_TyPackage _ -> typ_to_string t
  | _ -> "(" ^ typ_to_string t ^ ")"

and typ_atom_to_string (t: ast_typ) =
  match t.node with
    AST_TyVar x -> x
  | AST_TyPackage _ -> typ_to_string t
  | _ -> "(" ^ typ_to_string t ^ ")"

(* Convert term to string *)
let rec ast_to_string (lvl: int) (trm: ast) =
  match trm.node with
    AST_Unit -> "()"
  | AST_Lit v -> Common.External.ext_value_to_string v
  | AST_String s -> "\"" ^ String.escaped s ^ "\""
  | AST_Binop (op, t1, t2) ->
    "(" ^ ast_to_string lvl t1 ^ " " ^ Common.External.binop_to_string op ^ " " ^
    ast_to_string lvl t2 ^ ")"
  | AST_Unop (op, t) ->
    Common.External.unop_to_string op ^ "(" ^ ast_to_string lvl t ^ ")"
  | AST_If (c, t, u) ->
    "if(" ^ ast_to_string lvl c ^ ") then " ^ ast_to_string lvl t ^
    " else " ^ ast_to_string lvl u
  | AST_Var x -> x
  | AST_Lent x -> "&" ^ x
  | AST_App (t, u) ->
    ast_app_to_string lvl t ^ "(" ^ ast_to_string lvl u ^ ")"
  | AST_Ins (t, ty) ->
    ast_app_to_string lvl t ^ "{" ^ typ_to_string ty ^ "}"
  | AST_Lam (u, ty_args, tm_args, body) ->
    let ty_args_str = String.concat "" (List.map type_arg_to_string ty_args) in
    let tm_args_str = String.concat "" (List.map term_arg_to_string tm_args) in
    "fun " ^ ty_args_str ^ tm_args_str ^
    (if u = Common.Uses.Lin then " =o " else " => ") ^ ast_to_string lvl body
  | AST_Let (x, ty_opt, t, u) ->
    let ty_str = match ty_opt with
        None -> "" | Some ty -> ": " ^ typ_to_string ty
    in
    "let " ^ x.node ^ ty_str ^ " = " ^ ast_to_string lvl t ^ " in" ^
    ident lvl ^ ast_to_string lvl u
  | AST_Pack (m, p) -> "(module " ^ m ^ ": " ^ package_to_string p ^ ")"
  | AST_Unpack (x, t, p, u) ->
    "let module " ^ x ^ " = (val " ^ ast_to_string lvl t ^ ": " ^
    package_to_string p ^ ") in" ^ ident lvl ^ ast_to_string lvl u
  | AST_Do (m, t) ->
    "do " ^ m ^ " { " ^ ast_to_string lvl t ^ " }"
  | AST_LetBang (x, ty_opt, t, u) ->
    let ty_str = match ty_opt with
        None -> "" | Some ty -> ": " ^ typ_to_string ty
    in
    "let! " ^ x.node ^ ty_str ^ " = " ^ ast_to_string lvl t ^ " in" ^
    ident lvl ^ ast_to_string lvl u
  | AST_ReturnBang t ->
    "return! " ^ ast_to_string lvl t
  | AST_LetBangMatch (t, (_, xtor, _, tm_binders, u)) ->
    "let! " ^ xtor ^
    String.concat "" (List.map (fun x -> "(" ^ x ^ ")") tm_binders) ^
    " = " ^ ast_to_string lvl t ^ " in" ^ ident lvl ^ ast_to_string lvl u
  | AST_LetBangPair (_, vars, t, u) ->
    "let! (" ^ String.concat ", " vars ^ ") = " ^ ast_to_string lvl t ^
    " in" ^ ident lvl ^ ast_to_string lvl u
  | AST_Match (t, clauses) ->
    let clauses_str =
      clauses
      |> (List.map (clause_to_string (lvl + 2)))
      |> String.concat (ident lvl ^ "; ")
    in
    (if lvl = 1 then "" else ident lvl) ^ "match " ^ ast_to_string lvl t ^ " with" ^
    ident lvl ^ "{ " ^ clauses_str ^
    ident lvl ^ "}"
  | AST_LetPair (vars, t, u) ->
    "let (" ^ String.concat ", " vars ^ ") = " ^ ast_to_string lvl t ^ " in" ^
    ident lvl ^ ast_to_string lvl u
  | AST_Tuple ts ->
    "(" ^ String.concat ", " (List.map (ast_to_string lvl) ts) ^ ")"
  | AST_New (ty_opt, clauses) ->
    let ty_str =
      match ty_opt with None -> "" | Some ty -> " " ^ typ_atom_to_string ty
    in
    let clauses_str = String.concat "; " (List.map (clause_to_string lvl) clauses) in
    "new" ^ ty_str ^ " { " ^ clauses_str ^ " }"
  | AST_Xtor (name, ty_args, tm_args) ->
    let ty_args_str =
      String.concat "" (List.map (fun ty -> "{" ^ typ_to_string ty ^ "}") ty_args)
    in
    let tm_args_str =
      String.concat "" (List.map (fun tm -> "(" ^ ast_to_string lvl tm ^ ")") tm_args)
    in
    name ^ ty_args_str ^ tm_args_str
  | AST_Alloc ty ->
    "alloc{" ^ typ_to_string ty ^ "}()"
  | AST_Fill (d, t) ->
    "fill(" ^ ast_to_string lvl d ^ ")(" ^ ast_to_string lvl t ^ ")"
  | AST_Unfold (dvars, d, (ctor, ty_args), body) ->
    let dvars_str = String.concat ", " dvars in
    let ty_args_str = String.concat "" (List.map (fun ty -> "{" ^ typ_to_string ty ^ "}") ty_args) in
    "let (" ^ dvars_str ^ ") = " ^ ast_to_string lvl d ^ " @ " ^
    ast_to_string lvl ctor ^ ty_args_str ^ " in" ^
    ident lvl ^ ast_to_string lvl body
  | AST_Update (t, d, u) ->
    "update " ^ ast_to_string lvl t ^ " with { (" ^ d ^ ") => " ^
    ast_to_string lvl u ^ " }"
  | AST_Compose (t, u) ->
    "compose(" ^ ast_to_string lvl t ^ ")(" ^ ast_to_string lvl u ^ ")"
  | AST_Finalize t ->
    "finalize(" ^ ast_to_string lvl t ^ ")"
  | AST_Extern symbol -> "\"" ^ symbol ^ "\""

and ast_app_to_string (lvl: int) (t: ast) =
  match t.node with
    AST_Lit _ | AST_String _ | AST_Var _ | AST_Lent _ | AST_Binop _ | AST_Unop _ | AST_App _ | AST_Ins _ | AST_Xtor _
  | AST_Alloc _ | AST_Fill _ | AST_Compose _ | AST_Finalize _ | AST_Pack _ ->
      ast_to_string lvl t
  | _ -> "(" ^ ast_to_string lvl t ^ ")"

and term_arg_to_string ((x: binder), ty_opt) =
  match ty_opt with
    None -> x.node
  | Some ty -> "(" ^ x.node ^ ": " ^ typ_to_string ty ^ ")"

and clause_to_string (lvl: int) (_, xtor, ty_binders, tm_binders, body) =
  let ty_binders_str = String.concat "" (List.map (fun x -> "{" ^ x ^ "}") ty_binders) in
  let tm_binders_str = String.concat "" (List.map (fun x -> "(" ^ x ^ ")") tm_binders) in
  xtor ^ ty_binders_str ^ tm_binders_str ^ " => " ^ ast_to_string lvl body

(* Convert constructor declaration to string *)
let xtor_to_string (xtor : ast_xtor) =
  let ty_args_str =
    String.concat " " (List.map type_arg_to_string xtor.type_args) in
  let tm_args_str = 
    match xtor.term_args with
      [] -> ""
    | tm_types -> String.concat " -> " (List.map typ_to_string tm_types)
  in
  let args_sep = if ty_args_str = "" || tm_args_str = "" then "" else " " in
  xtor.name ^ ": " ^ ty_args_str ^ args_sep ^ tm_args_str

(* Convert type definition to string *)
let type_def_to_string = function
    AST_TyAlias (name, ty_args, ty) ->
    let ty_args_str = String.concat "" (List.map type_arg_to_string ty_args) in
    "type " ^ name ^ ty_args_str ^ " = " ^ typ_to_string ty
  | AST_TyData dec ->
    let xtors_str =
      String.concat (ident 1 ^ "; ") (List.map xtor_to_string dec.clauses)
    in
    "data " ^ dec.name ^ ": " ^ kind_to_string dec.kind ^ 
    " where" ^ ident 1 ^ "{ " ^ xtors_str ^ ident 1 ^ "}"
  | AST_TyCode dec ->
    let xtors_str =
      String.concat (ident 1 ^ "; ") (List.map xtor_to_string dec.clauses)
    in
    "code " ^ dec.name ^ ": " ^ kind_to_string dec.kind ^ 
    " where" ^ ident 1 ^ "{ " ^ xtors_str ^ ident 1 ^"}"
  | AST_TyAbstract (name, usage, kind) ->
    "type " ^ usage_to_string usage ^ name ^ ": " ^ kind_to_string kind

(* Convert what a definition declares to string, after its first word *)
let declared_to_string (spec: ast_val_spec) =
  let ty_args_str = String.concat "" (List.map type_arg_to_string spec.type_args) in
  let tm_args_str = String.concat "" (List.map (fun (x, ty) ->
    "(" ^ x ^ ": " ^ typ_to_string ty ^ ")") spec.term_args)
  in
  spec.name ^ ty_args_str ^ tm_args_str ^
  ": " ^ typ_to_string spec.return_type

let val_spec_to_string (spec: ast_val_spec) =
  "val " ^ declared_to_string spec

(* Convert term definition to string *)
let term_def_to_string def =
  "let " ^ declared_to_string (spec_of_def def) ^
  " =" ^ ident 1 ^ ast_to_string 1 def.body

let rec modtype_to_string = function
    AST_SigName name -> name
  | AST_Sig specs ->
      let spec_to_string = function
          AST_SpecType td -> type_def_to_string td
        | AST_SpecVal spec -> val_spec_to_string spec
        | AST_SpecModule (name, s) ->
            "module " ^ name ^ ": " ^ modtype_to_string s
      in
      "sig\n\n" ^ String.concat "\n\n" (List.map spec_to_string specs) ^
      "\n\nend"
  | AST_FunctorType (x, s, result) ->
      "functor (" ^ x ^ ": " ^ modtype_to_string s ^ ") -> " ^
      modtype_to_string result

(* Convert all definitions to string *)
let rec defs_to_string (defs: ast_defs) =
  let rec module_to_string = function
      AST_Struct items -> "struct\n\n" ^ defs_to_string items ^ "\n\nend"
    | AST_ModPath name -> name
    | AST_Seal (m, s) ->
        "(" ^ module_to_string m ^ " : " ^ modtype_to_string s ^ ")"
    | AST_Functor (x, s, body) ->
        "functor (" ^ x ^ ": " ^ modtype_to_string s ^ ") => " ^
        module_to_string body
    | AST_Apply (m, arg) -> module_to_string m ^ "(" ^ arg ^ ")"
  in
  let item_to_string (item: ast_item) =
    match item.node with
      AST_Type td -> type_def_to_string td
    | AST_Term tm -> term_def_to_string tm
    | AST_Module (name, AST_Seal (m, s)) ->
        "module " ^ name ^ ": " ^ modtype_to_string s ^ " = " ^
        module_to_string m
    | AST_Module (name, m) -> "module " ^ name ^ " = " ^ module_to_string m
    | AST_Signature (name, s) ->
        "signature " ^ name ^ " = " ^ modtype_to_string s
    | AST_Open name -> "open " ^ name
    | AST_Include (name, _) -> "include " ^ name
  in
  String.concat "\n\n" (List.map item_to_string defs)
