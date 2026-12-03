(**
  Module: Lang.Syntax
  Description: Abstract syntax of surface language.
  
  This module defines the abstract syntax of the surface language.
*)

(** Kinds in the surface language.
    - AST_KStar: the base kind "type"
    - AST_KArrow: arrow kinds k1 -> k2
    - AST_KApp: promoted data type applied to kind arguments, e.g. nat, vec(type)(nat)
*)
type ast_kind = 
    AST_KStar 
  | AST_KArrow of ast_kind * ast_kind
  | AST_KApp of string * ast_kind list

type ast_typ =
    AST_TyVar of string
  | AST_TyApp of ast_typ * (ast_typ list)
  (* a -> b (Unr) or a -o b (Lin): the usage of the function values *)
  | AST_TyFun of Common.Uses.use * ast_typ * ast_typ
  | AST_TyAll of (string * ast_kind option) * ast_typ

type ast =
  (* () *)
    AST_Unit
  (* n *)
  | AST_Int of int64
  (* t + u *)
  | AST_Add of ast * ast
  (* t - u *)
  | AST_Sub of ast * ast
  (* t * u *)
  | AST_Mul of ast * ast
  (* t / u *)
  | AST_Div of ast * ast
  (* t % u (remainder) *)
  | AST_Rem of ast * ast
  (* ifz(n) then t else u *)
  | AST_Ifz of ast * ast * ast
  (* x *)
  | AST_Var of string
  (* t(u) *)
  | AST_App of ast * ast
  (* t{ty} *)
  | AST_Ins of ast * ast_typ
  (* (fun {a: k} x (y: a) => t), or with =o for a one-shot function (Lin) *)
  | AST_Lam of Common.Uses.use * type_args * term_args * ast
  (* let x = t in u or let x: a = t in u *)
  | AST_Let of string * (ast_typ option) * ast * ast
  (* match t with clauses *)
  | AST_Match of ast * (ast_clause list)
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

and type_args = (string * (ast_kind option)) list
and term_args = (string * (ast_typ option)) list

and ast_clause =
  (* xtor{ai's}(xi's) => t; type binders and term binders (as identifiers), and body *)
  string * (string list) * (string list) * ast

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
*)
type ast_type_def =
    AST_TyAlias of string * type_args * ast_typ  (* type t(a: k, ...) = ty *)
  | AST_TyData of ast_type_dec
  | AST_TyCode of ast_type_dec

(*
  top-level term:
    let f {a0: k0} ... {aM: kM} (x0: t0) ... (xN: tN) : ty = t
  argument types and return type are mandatory
*)
type ast_term_def =
  { name: string
  ; type_args: type_args
  ; type_uses: Common.Uses.use list  (* usage bound of each type argument *)
  ; term_args: (string * ast_typ) list
  ; return_type: ast_typ
  ; body: ast
  }

(*
  type t = ...
  
  let f {a0: k0} ... {aM: kM} (x0: t0) ... (xN: tN) : ty = t

  data td = ...

  let g {b0: k0} ... {bP: kP} (y0: s0) ... (yQ: sQ) : sy = u

  ...
*)
type ast_defs =
  { type_defs: ast_type_def list
  ; term_defs: ast_term_def list
  }

(* ===== TO_STRING FUNCTIONS ===== *)

let ident n = "\n" ^ String.make (2 * n) ' '

(* Convert kind to string *)
let rec kind_to_string = function
    AST_KStar -> "type"
  | AST_KArrow (k1, k2) ->
    let k1_str =
      match k1 with
        AST_KStar | AST_KApp (_, []) -> kind_to_string k1
      | AST_KArrow _ | AST_KApp _ -> "(" ^ kind_to_string k1 ^ ")"
    in
    k1_str ^ " -> " ^ kind_to_string k2
  | AST_KApp (name, []) -> name
  | AST_KApp (name, args) ->
    name ^ String.concat "" (List.map (fun k -> "(" ^ kind_to_string k ^ ")") args)

(* Convert type to string *)
let rec typ_to_string = function
    AST_TyVar x -> x
  | AST_TyApp (t, args) ->
    let t_str = typ_app_base_to_string t in
    let args_str = List.map (fun arg -> "(" ^ typ_to_string arg ^ ")") args in
    t_str ^ String.concat "" args_str
  | AST_TyFun (u, t1, t2) ->
    let t1_str = match t1 with
        AST_TyFun _ -> "(" ^ typ_to_string t1 ^ ")"
      | _ -> typ_to_string t1
    in
    t1_str ^ (if u = Common.Uses.Lin then " -o " else " -> ") ^ typ_to_string t2
  | AST_TyAll ((x, k_opt), t) ->
    let k_str = match k_opt with
        None -> "" | Some k -> ": " ^ kind_to_string k
    in
    "{" ^ x ^ k_str ^ "} " ^ typ_to_string t

and typ_app_base_to_string = function
    AST_TyVar x -> x
  | AST_TyApp _ as t -> typ_to_string t
  | t -> "(" ^ typ_to_string t ^ ")"

and typ_atom_to_string = function
    AST_TyVar x -> x
  | t -> "(" ^ typ_to_string t ^ ")"

(* Convert term to string *)
let rec ast_to_string (lvl: int) = function
    AST_Unit -> "()"
  | AST_Int n -> Int64.to_string n
  | AST_Add (t1, t2) ->
    "(" ^ ast_to_string lvl t1 ^ " + " ^ ast_to_string lvl t2 ^ ")"
  | AST_Sub (t1, t2) ->
    "(" ^ ast_to_string lvl t1 ^ " - " ^ ast_to_string lvl t2 ^ ")"
  | AST_Mul (t1, t2) ->
    "(" ^ ast_to_string lvl t1 ^ " * " ^ ast_to_string lvl t2 ^ ")"
  | AST_Div (t1, t2) ->
    "(" ^ ast_to_string lvl t1 ^ " / " ^ ast_to_string lvl t2 ^ ")"
  | AST_Rem (t1, t2) ->
    "(" ^ ast_to_string lvl t1 ^ " % " ^ ast_to_string lvl t2 ^ ")"
  | AST_Ifz (n, t, u) ->
    "ifz(" ^ ast_to_string lvl n ^ ") then " ^ ast_to_string lvl t ^
    " else " ^ ast_to_string lvl u
  | AST_Var x -> x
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
    "let " ^ x ^ ty_str ^ " = " ^ ast_to_string lvl t ^ " in" ^
    ident lvl ^ ast_to_string lvl u
  | AST_Match (t, clauses) ->
    let clauses_str =
      clauses
      |> (List.map (clause_to_string (lvl + 2)))
      |> String.concat (ident lvl ^ "; ")
    in
    (if lvl = 1 then "" else ident lvl) ^ "match " ^ ast_to_string lvl t ^ " with" ^
    ident lvl ^ "{ " ^ clauses_str ^
    ident lvl ^ "}"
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

and ast_app_to_string (lvl: int) = function
    AST_Int _ | AST_Var _ | AST_Add _ | AST_Sub _ | AST_App _ | AST_Ins _ | AST_Xtor _
  | AST_Alloc _ | AST_Fill _ | AST_Compose _ | AST_Finalize _ as t ->
      ast_to_string lvl t
  | t -> "(" ^ ast_to_string lvl t ^ ")"

and type_arg_to_string (x, k_opt) =
  match k_opt with
    None -> "{" ^ x ^ "}"
  | Some k -> "{" ^ x ^ ": " ^ kind_to_string k ^ "}"

and term_arg_to_string (x, ty_opt) =
  match ty_opt with
    None -> x
  | Some ty -> "(" ^ x ^ ": " ^ typ_to_string ty ^ ")"

and clause_to_string (lvl: int) (xtor, ty_binders, tm_binders, body) =
  let ty_binders_str = String.concat "" (List.map (fun x -> "{" ^ x ^ "}") ty_binders) in
  let tm_binders_str = String.concat "" (List.map (fun x -> "(" ^ x ^ ")") tm_binders) in
  xtor ^ ty_binders_str ^ tm_binders_str ^ " => " ^ ast_to_string lvl body

(* Convert constructor declaration to string *)
let xtor_to_string (xtor : ast_xtor) =
  let ty_args_str = String.concat " " (List.map (fun (x, k_opt) ->
    match k_opt with
      None -> "{" ^ x ^ "}"
    | Some k -> "{" ^ x ^ ": " ^ kind_to_string k ^ "}"
  ) xtor.type_args) in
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

(* Convert term definition to string *)
let term_def_to_string def =
  let ty_args_str = String.concat "" (List.map type_arg_to_string def.type_args) in
  let tm_args_str = String.concat "" (List.map (fun (x, ty) ->
    "(" ^ x ^ ": " ^ typ_to_string ty ^ ")") def.term_args)
  in
  "let " ^ def.name ^ ty_args_str ^ tm_args_str ^ 
  ": " ^ typ_to_string def.return_type ^ 
  " =" ^ ident 1 ^ ast_to_string 1 def.body

(* Convert all definitions to string *)
let defs_to_string defs =
  let type_strs = List.map type_def_to_string defs.type_defs in
  let term_strs = List.map term_def_to_string defs.term_defs in
  let all_strs = type_strs @ term_strs in
  String.concat "\n\n" all_strs
