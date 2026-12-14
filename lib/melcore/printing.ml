(**
  Module: Melcore.Printing
  Description: Pretty-printing for Melcore types and terms.
  
  Formats output similarly to the surface syntax (Lang.Syntax).
*)

open Common.Identifiers
open Common.External
open Common.Uses
open Types.MelcoreTypes
open Terms

(* ========================================================================= *)
(* Configuration                                                             *)
(* ========================================================================= *)

type config =
  { indent_size: int
  ; show_kinds: bool   (* Whether to show kind annotations on binders *)
  ; show_types: bool   (* Whether to show type annotations on terms *)
  }

let default_config =
  { indent_size = 2
  ; show_kinds = false
  ; show_types = false
  }

(* ========================================================================= *)
(* Utilities                                                                 *)
(* ========================================================================= *)

let indent n = "\n" ^ String.make n ' '

let parens s = "(" ^ s ^ ")"
let braces s = "{" ^ s ^ "}"
let brackets s = "[" ^ s ^ "]"

(* ========================================================================= *)
(* Identifier printing                                                       *)
(* ========================================================================= *)

let pp_ident (id: Ident.t) : string = Ident.name id

let pp_path (p: Path.t) : string = Path.name p

(* An xtor is shown without the type it belongs to *)
let pp_xtor_name (x: sym) : string = Path.basename x

(* ========================================================================= *)
(* Type/Kind printing                                                        *)
(* ========================================================================= *)

(* In the modular type system, kinds are just types with Base polarity *)
let rec pp_kind ?(cfg=default_config) (k: typ) : string =
  ignore cfg;
  match k with
    Base (Typ Unr) -> "type"
  | Base (Typ Lin) -> "lin type"
  | Base (Typ Era) -> "era type"
  | Arrow (k1, k2) ->
      let s1 = match k1 with
          Arrow _ -> parens (pp_kind k1)
        | _ -> pp_kind k1
      in
      s1 ^ " -> " ^ pp_kind k2
  | _ -> pp_typ ~cfg k  (* Fall back to type printing for other cases *)

and pp_typ ?(cfg=default_config) ?(nested=false) (t: typ) : string =
  match t with
    Base _ -> pp_kind ~cfg t
  | Arrow (k1, k2) ->
      let s1 = match k1 with
          Arrow _ -> parens (pp_typ ~cfg ~nested:true k1)
        | _ -> pp_typ ~cfg ~nested:true k1
      in
      let inner = s1 ^ " -> " ^ pp_typ ~cfg ~nested:false k2 in
      if nested then parens inner else inner
  | Ext t -> ext_type_to_string t
  | TVar id -> pp_ident id
  | TMeta id -> "?" ^ pp_ident id
  | TApp (head, args) ->
      let args_str = List.map (fun a -> parens (pp_typ ~cfg ~nested:false a)) args in
      pp_typ ~cfg head ^ String.concat "" args_str
  | Sgn (name, []) -> pp_path name
  | Sgn (s, [dom; cod]) when Common.Types.Prim.arrow_dtor s <> None ->
      (* Depolarize to show user-level types *)
      let dom_str = match dom with
          Sgn (s, [_; _]) when Common.Types.Prim.arrow_dtor s <> None ->
            parens (pp_typ ~cfg ~nested:true dom)
        | Forall _ -> parens (pp_typ ~cfg ~nested:true dom)
        | _ -> pp_typ ~cfg ~nested:true dom
      in
      let arrow =
        if Path.equal s Common.Types.Prim.lolli_sym then " -o " else " -> " in
      let inner = dom_str ^ arrow ^ pp_typ ~cfg ~nested:false cod in
      if nested then parens inner else inner
  | Sgn (name, args) ->
      let name_str = pp_path name in
      let args_str = List.map (fun a -> parens (pp_typ ~cfg ~nested:false a)) args in
      name_str ^ String.concat "" args_str
  | PromotedCtor (dec, ctor, []) ->
      "'" ^ pp_path dec ^ "." ^ pp_xtor_name ctor
  | PromotedCtor (dec, ctor, args) ->
      let base = "'" ^ pp_path dec ^ "." ^ pp_xtor_name ctor in
      let args_str = List.map (fun a -> parens (pp_typ ~cfg ~nested:false a)) args in
      base ^ String.concat "" args_str
  | PromotedFun (f, args) ->
      let args_str = List.map (fun a -> parens (pp_typ ~cfg ~nested:false a)) args in
      pp_path f ^ String.concat "" args_str
  | Forall (x, k, body) ->
      (* Depolarize body to show user-level type *)
      let inner = pp_binder ~cfg (x, k) ^ " " ^ pp_typ ~cfg ~nested:false body in
      if nested then parens inner else inner
  | Dest t ->
      "dest(" ^ pp_typ ~cfg t ^ ")"

(* A type variable where it is bound: {a}, {lin a}, with show_kinds {a: k} *)
and pp_binder ?(cfg=default_config) ((id, k): Ident.t * typ) : string =
  let bound = match kind_usage k with
      Unr -> "" | Lin -> "lin " | Era -> "era " in
  let k_str = if cfg.show_kinds then ": " ^ pp_kind ~cfg (plain_kind k) else "" in
  braces (bound ^ pp_ident id ^ k_str)

and pp_typ_base ?(cfg=default_config) (t: typ) : string =
  match t with
    Ext _ | TVar _ | TMeta _ | Sgn (_, []) -> pp_typ ~cfg t
  | _ -> parens (pp_typ ~cfg t)

(* pp_typ_atom: types that don't need outer parens in most contexts.
   App (Sgn with args) is included because its arguments are already parenthesized.
   Only Fun and Forall need parens since they use infix/prefix syntax. *)
and pp_typ_atom ?(cfg=default_config) (t: typ) : string =
  match t with
    Base _ | Ext _ | TVar _ | TMeta _ | TApp _ | Sgn _ | PromotedCtor _
  | PromotedFun _ | Arrow _ -> pp_typ ~cfg t
  | Forall _ -> parens (pp_typ ~cfg t)
  | Dest t -> "dest" ^ parens (pp_typ ~cfg t)

(* ========================================================================= *)
(* Xtor printing                                                             *)
(* ========================================================================= *)

let pp_chiral_typ ?(cfg=default_config) (ct: chiral_typ) : string =
  pp_typ ~cfg (strip_chirality ct)

(** Print an xtor with its polarity context.
    - For constructors (data/positive): {qi's} arg0 -> ... -> argN -> main
    - For destructors (codata/negative): {qi's} main -> argN -> ... -> arg0 *)
let pp_xtor_with_polarity ?(cfg=default_config) (is_data: bool) (x: xtor) : string =
  let name = pp_xtor_name x.name in
  let params_str = String.concat " "
    (List.map (pp_binder ~cfg) (x.quantified @ x.existentials)) in
  let args = List.map (pp_chiral_typ ~cfg) x.argument_types in
  let main_str = pp_typ ~cfg x.main in
  let components =
    if is_data then
      (* Constructor: arg0 -> ... -> argN -> main *)
      args @ [main_str]
    else
      (* Destructor: main -> argN -> ... -> arg0 *)
      [main_str] @ List.rev args
  in
  let body_str = String.concat " -> " components in
  let sep = if params_str = "" then "" else " " in
  name ^ ": " ^ params_str ^ sep ^ body_str

(** Print an xtor assuming constructor format (for backwards compatibility) *)
let pp_xtor ?(cfg=default_config) (x: xtor) : string =
  pp_xtor_with_polarity ~cfg true x

(* ========================================================================= *)
(* Declaration printing                                                      *)
(* ========================================================================= *)

let pp_dec_full ?(cfg=default_config) ?(lvl=0) (d: dec) : string =
  let is_data = (d.data_sort = Data) in
  let keyword = if is_data then "data" else "code" in
  let name = pp_path d.name in
  let kind_str =
    if d.param_kinds = [] then "type"
    else String.concat " -> " (List.map (pp_kind ~cfg) d.param_kinds) ^ " -> type"
  in
  let xtors_str =
    if d.xtors = [] then "{ }"
    else
      let xtor_strs = List.map (pp_xtor_with_polarity ~cfg is_data) d.xtors in
      "{ " ^ String.concat (indent (lvl + cfg.indent_size) ^ "; ") xtor_strs ^
      indent lvl ^ "}"
  in
  keyword ^ " " ^ name ^ ": " ^ kind_str ^ " where" ^
  indent lvl ^ xtors_str

(* ========================================================================= *)
(* Term printing                                                             *)
(* ========================================================================= *)

let rec pp_term ?(cfg=default_config) ?(lvl=0) (tm: term) : string =
  match tm with
    Lit v -> ext_value_to_string v
  
  | Binop ((Poke | Poke8 | Slot) as op, t1, t2) ->
      binop_to_string op ^ parens (pp_term ~cfg ~lvl t1) ^
        parens (pp_term ~cfg ~lvl t2)

  | Binop (op, t1, t2) ->
      parens (pp_term ~cfg ~lvl t1 ^ " " ^ binop_to_string op ^ " " ^
        pp_term ~cfg ~lvl t2)
  
  | Unop (op, t) ->
      unop_to_string op ^ parens (pp_term ~cfg ~lvl t)
  
  | Var x -> pp_ident x
  
  | Sym p -> pp_path p
  
  | App (t, u) ->
      pp_term_app ~cfg ~lvl t ^ parens (pp_term ~cfg ~lvl u)
  
  | Ins (t, ty) ->
      pp_term_app ~cfg ~lvl t ^ braces (pp_typ ~cfg ty)
  
  | Lam (u, x, ty_opt, body) ->
      let ty_str = match ty_opt with
          None -> pp_ident x
        | Some ty -> parens (pp_ident x ^ ": " ^ pp_typ ~cfg ty)
      in
      "fun " ^ ty_str ^ (if u = Common.Uses.Lin then " =o " else " => ") ^
      pp_term ~cfg ~lvl body
  
  | All ((x, k), body) ->
      "fun " ^ pp_binder ~cfg (x, k) ^ " => " ^ pp_term ~cfg ~lvl body
  
  | Let (x, ty_opt, t, u) ->
      let ty_str = match ty_opt with
          None -> "" | Some ty -> ": " ^ pp_typ ~cfg ty
      in
      "let " ^ pp_ident x ^ ty_str ^ " = " ^ pp_term ~cfg ~lvl t ^ " in" ^
      indent lvl ^ pp_term ~cfg ~lvl u
  
  | Match (t, branches) ->
      let branches_str =
        branches
        |> List.map (pp_branch ~cfg ~lvl:(lvl + cfg.indent_size))
        |> String.concat (indent lvl ^ "; ")
      in
      "match " ^ pp_term ~cfg ~lvl t ^ " with" ^
      indent lvl ^ "{ " ^ branches_str ^
      indent lvl ^ "}"
  
  | New (ty_opt, branches) ->
      let ty_str = match ty_opt with
          None -> "" | Some ty -> " " ^ pp_typ_atom ~cfg ty
      in
      let branches_str =
        branches
        |> List.map (pp_branch ~cfg ~lvl:(lvl + cfg.indent_size))
        |> String.concat (indent lvl ^ "; ")
      in
      "new" ^ ty_str ^
      indent lvl ^ "{ " ^ branches_str ^
      indent lvl ^ "}"
  
  | Ctor (_, xtor, ty_args, tm_args) ->
      let name = pp_xtor_name xtor in
      let ty_args_str = List.map (fun a -> braces (pp_typ ~cfg a)) ty_args in
      let tm_args_str = List.map (fun a -> parens (pp_term ~cfg ~lvl a)) tm_args in
      name ^ String.concat "" ty_args_str ^ String.concat "" tm_args_str
  
  | Dtor (_, xtor, ty_args, tm_args) ->
      let name = pp_xtor_name xtor in
      let ty_args_str = List.map (fun a -> braces (pp_typ ~cfg a)) ty_args in
      let tm_args_str = List.map (fun a -> parens (pp_term ~cfg ~lvl a)) tm_args in
      name ^ String.concat "" ty_args_str ^ String.concat "" tm_args_str
  
  | If (c, t, e) ->
      "if " ^ pp_term ~cfg ~lvl c ^ " then " ^
      pp_term ~cfg ~lvl t ^ " else " ^ pp_term ~cfg ~lvl e
  
  (* Destination primitives *)
  | Alloc ty ->
      "alloc" ^ braces (pp_typ ~cfg ty) ^ "()"
  
  | Fill (d, t) ->
      "fill" ^ parens (pp_term ~cfg ~lvl d) ^ parens (pp_term ~cfg ~lvl t)
  
  | Unfold (dvars, d, (_, xtor, ty_args), body) ->
      let dvars_str = List.map pp_ident dvars |> String.concat ", " in
      let ty_args_str = List.map (fun a -> braces (pp_typ ~cfg a)) ty_args |> String.concat "" in
      "let " ^ parens dvars_str ^ " = " ^ pp_term ~cfg ~lvl d ^ " @ " ^
      pp_xtor_name xtor ^ ty_args_str ^ " in" ^
      indent lvl ^ pp_term ~cfg ~lvl body
  
  | Update (t, d, u) ->
      "update " ^ pp_term ~cfg ~lvl t ^ " with { " ^
      parens (pp_ident d) ^ " => " ^ pp_term ~cfg ~lvl u ^ " }"
  
  | Compose (t, u) ->
      "compose" ^ parens (pp_term ~cfg ~lvl t) ^ parens (pp_term ~cfg ~lvl u)
  
  | Finalize t ->
      "finalize" ^ parens (pp_term ~cfg ~lvl t)

  | Take (ann, p) ->
      "Unsafe.take" ^
      (match ann with Some a -> braces (pp_typ ~cfg a) | None -> "") ^
      parens (pp_term ~cfg ~lvl p)

  | Put (p, t) ->
      "Unsafe.put" ^ parens (pp_term ~cfg ~lvl p) ^ parens (pp_term ~cfg ~lvl t)

  | Abort (ann, t) ->
      "Unsafe.abort" ^
      (match ann with Some a -> braces (pp_typ ~cfg a) | None -> "") ^
      parens (pp_term ~cfg ~lvl t)

  | Cast (ann, t) ->
      "Unsafe.cast" ^
      (match ann with Some a -> braces (pp_typ ~cfg a) | None -> "") ^
      parens (pp_term ~cfg ~lvl t)

  | Extern (f, args) ->
      "extern \"" ^ f.symbol ^ "\"" ^
      String.concat "" (List.map (fun a -> parens (pp_term ~cfg ~lvl a)) args)

  | At (_, t) -> pp_term ~cfg ~lvl t

  | Invalid _ -> "<invalid>"

and pp_term_app ?(cfg=default_config) ?(lvl=0) (tm: term) : string =
  match bare tm with
    Lit _ | Var _ | Sym _ | Binop _ | Unop _ | App _ | Ins _ 
  | Ctor _ | Dtor _ | Alloc _ | Fill _ | Compose _ | Finalize _
  | Take _ | Put _ | Abort _ | Cast _ | Extern _ ->
      pp_term ~cfg ~lvl tm
  | _ -> parens (pp_term ~cfg ~lvl tm)

and pp_branch ?(cfg=default_config) ?(lvl=0) ((xtor, ty_vars, tm_vars, body): branch) : string =
  let name = pp_xtor_name xtor in
  let ty_vars_str = List.map (fun x -> braces (pp_ident x)) ty_vars in
  let tm_vars_str = List.map (fun x -> parens (pp_ident x)) tm_vars in
  (* For multi-line bodies like Match/New, put on new line with extra indentation *)
  let body_str = match bare body with
      Match _ | New _ ->
        let body_lvl = lvl + cfg.indent_size in
        indent body_lvl ^ pp_term ~cfg ~lvl:body_lvl body
    | _ -> pp_term ~cfg ~lvl body
  in
  name ^ String.concat "" ty_vars_str ^ String.concat "" tm_vars_str ^ " => " ^ body_str

(* ========================================================================= *)
(* Typed term printing                                                       *)
(* ========================================================================= *)

let rec pp_typed_term ?(cfg=default_config) ?(lvl=0) (tm: typed_term) : string =
  match tm with
    TypedLit v -> ext_value_to_string v
  
  | TypedBinop ((Poke | Poke8 | Slot) as op, t1, t2) ->
      binop_to_string op ^ parens (pp_typed_term ~cfg ~lvl t1) ^
        parens (pp_typed_term ~cfg ~lvl t2)

  | TypedBinop (op, t1, t2) ->
      parens (pp_typed_term ~cfg ~lvl t1 ^ " " ^ binop_to_string op ^ " " ^
        pp_typed_term ~cfg ~lvl t2)
  
  | TypedUnop (op, t) ->
      unop_to_string op ^ parens (pp_typed_term ~cfg ~lvl t)
  
  | TypedVar (x, ty) ->
      if cfg.show_types then pp_ident x ^ " : " ^ pp_typ ~cfg ty
      else pp_ident x
  
  | TypedSym (p, ty) ->
      if cfg.show_types then pp_path p ^ " : " ^ pp_typ ~cfg ty
      else pp_path p
  
  | TypedApp (t, u, _) ->
      pp_typed_term_app ~cfg ~lvl t ^ parens (pp_typed_term ~cfg ~lvl u)
  
  | TypedIns (t, ty, _, _) ->
      pp_typed_term_app ~cfg ~lvl t ^ braces (pp_typ ~cfg ty)
  
  | TypedLam (x, ty, body, fun_ty) ->
      let arrow = match fun_ty with
          Sgn (s, _) when Path.equal s Common.Types.Prim.lolli_sym -> " =o "
        | _ -> " => " in
      "fun " ^ parens (pp_ident x ^ ": " ^ pp_typ ~cfg ty) ^
      arrow ^ pp_typed_term ~cfg ~lvl body
  
  | TypedAll ((x, k), body, _) ->
      "fun " ^ pp_binder ~cfg (x, k) ^ " => " ^ pp_typed_term ~cfg ~lvl body
  
  | TypedLet (x, t, u, _) ->
      "let " ^ pp_ident x ^ " = " ^ pp_typed_term ~cfg ~lvl t ^ " in" ^
      indent lvl ^ pp_typed_term ~cfg ~lvl u
  
  | TypedMatch (t, branches, _) ->
      let branches_str =
        branches
        |> List.map (pp_typed_clause ~cfg ~lvl:(lvl + cfg.indent_size))
        |> String.concat (indent lvl ^ "; ")
      in
      (if lvl = 0 then "" else indent lvl) ^
      "match " ^ pp_typed_term ~cfg ~lvl t ^ " with" ^
      indent lvl ^ "{ " ^ branches_str ^
      indent lvl ^ "}"
  
  | TypedNew (branches, _) ->
      let branches_str =
        branches
        |> List.map (pp_typed_clause ~cfg ~lvl)
        |> String.concat "; "
      in
      "new { " ^ branches_str ^ " }"
  
  | TypedCtor (_, xtor, ty_args, args, _) ->
      let name = pp_xtor_name xtor in
      let ty_args_str = if ty_args = [] then ""
        else "{" ^ String.concat ", " (List.map (pp_typ ~cfg) ty_args) ^ "}"
      in
      let args_str = List.map (fun a -> parens (pp_typed_term ~cfg ~lvl a)) args in
      name ^ ty_args_str ^ String.concat "" args_str
  
  | TypedDtor (_, xtor, ty_args, args, _) ->
      let name = pp_xtor_name xtor in
      let ty_args_str = if ty_args = [] then ""
        else "{" ^ String.concat ", " (List.map (pp_typ ~cfg) ty_args) ^ "}"
      in
      let args_str = List.map (fun a -> parens (pp_typed_term ~cfg ~lvl a)) args in
      name ^ ty_args_str ^ String.concat "" args_str
  
  | TypedIf (c, t, e, _) ->
      "if " ^ pp_typed_term ~cfg ~lvl c ^ " then " ^
      pp_typed_term ~cfg ~lvl t ^ " else " ^ pp_typed_term ~cfg ~lvl e
  
  (* Destination primitives *)
  | TypedAlloc (ty, _) ->
      "alloc" ^ braces (pp_typ ~cfg ty) ^ "()"
  
  | TypedFill (d, t, _) ->
      "fill" ^ parens (pp_typed_term ~cfg ~lvl d) ^ parens (pp_typed_term ~cfg ~lvl t)
  
  | TypedUnfold (dvars, d, (_, xtor, ty_args), body, _) ->
      let dvars_str = List.map pp_ident dvars |> String.concat ", " in
      let ty_args_str = List.map (fun a -> braces (pp_typ ~cfg a)) ty_args |> String.concat "" in
      "let " ^ parens dvars_str ^ " = " ^ pp_typed_term ~cfg ~lvl d ^ " @ " ^
      pp_xtor_name xtor ^ ty_args_str ^ " in" ^
      indent lvl ^ pp_typed_term ~cfg ~lvl body
  
  | TypedUpdate (t, d, u, _) ->
      "update " ^ pp_typed_term ~cfg ~lvl t ^ " with { " ^
      parens (pp_ident d) ^ " => " ^ pp_typed_term ~cfg ~lvl u ^ " }"
  
  | TypedCompose (t, u, _) ->
      "compose" ^ parens (pp_typed_term ~cfg ~lvl t) ^ parens (pp_typed_term ~cfg ~lvl u)
  
  | TypedFinalize (t, _) ->
      "finalize" ^ parens (pp_typed_term ~cfg ~lvl t)

  | TypedTake (p, ty) ->
      "Unsafe.take" ^ braces (pp_typ ~cfg ty) ^ parens (pp_typed_term ~cfg ~lvl p)

  | TypedPut (p, t, _) ->
      "Unsafe.put" ^ parens (pp_typed_term ~cfg ~lvl p) ^
        parens (pp_typed_term ~cfg ~lvl t)

  | TypedAbort (t, ty) ->
      "Unsafe.abort" ^ braces (pp_typ ~cfg ty) ^ parens (pp_typed_term ~cfg ~lvl t)

  | TypedCast (t, ty) ->
      "Unsafe.cast" ^ braces (pp_typ ~cfg ty) ^ parens (pp_typed_term ~cfg ~lvl t)

  | TypedExtern (f, args) ->
      "extern \"" ^ f.symbol ^ "\"" ^
      String.concat ""
        (List.map (fun a -> parens (pp_typed_term ~cfg ~lvl a)) args)

and pp_typed_term_app ?(cfg=default_config) ?(lvl=0) (tm: typed_term) : string =
  match tm with
    TypedLit _ | TypedVar _ | TypedSym _ | TypedBinop _ | TypedUnop _ | TypedApp _ 
  | TypedIns _ | TypedCtor _ | TypedDtor _
  | TypedAlloc _ | TypedFill _ | TypedCompose _ | TypedFinalize _
  | TypedTake _ | TypedPut _ | TypedAbort _ | TypedCast _ | TypedExtern _ ->
      pp_typed_term ~cfg ~lvl tm
  | _ -> parens (pp_typed_term ~cfg ~lvl tm)

and pp_typed_clause ?(cfg=default_config) ?(lvl=0) 
    ((xtor, _ty_vars, tm_vars, body): typed_clause) : string =
  let name = pp_xtor_name xtor in
  let vars_str = List.map (fun x -> parens (pp_ident x)) tm_vars in
  name ^ String.concat "" vars_str ^ " => " ^ pp_typed_term ~cfg ~lvl body

(* ========================================================================= *)
(* Term definition printing                                                  *)
(* ========================================================================= *)

let pp_term_def ?(cfg=default_config) (def: term_def) : string =
  let name = pp_path def.name in
  let ty_args_str = List.map (pp_binder ~cfg) def.type_params |> String.concat "" in
  let tm_args_str = 
    def.term_params 
    |> List.map (fun (x, ty) -> parens (pp_ident x ^ ": " ^ pp_typ ~cfg ty))
    |> String.concat ""
  in
  let ret_str = pp_typ ~cfg def.return_type in
  let body_str = pp_term ~cfg ~lvl:cfg.indent_size def.body in
  "let " ^ name ^ ty_args_str ^ tm_args_str ^ ": " ^ ret_str ^ " =" ^
  indent cfg.indent_size ^ body_str

let pp_typed_term_def ?(cfg=default_config) (def: typed_term_def) : string =
  let name = pp_path def.name in
  let ty_args_str = List.map (pp_binder ~cfg) def.type_params |> String.concat "" in
  let tm_args_str = 
    def.term_params 
    |> List.map (fun (x, ty) -> parens (pp_ident x ^ ": " ^ pp_typ ~cfg ty))
    |> String.concat ""
  in
  let ret_str = pp_typ ~cfg def.return_type in
  let body_str = pp_typed_term ~cfg ~lvl:cfg.indent_size def.body in
  "let " ^ name ^ ty_args_str ^ tm_args_str ^ ": " ^ ret_str ^ " =" ^
  indent cfg.indent_size ^ body_str

(* ========================================================================= *)
(* Convenience functions                                                     *)
(* ========================================================================= *)

let typ_to_string = pp_typ ~cfg:default_config
let kind_to_string = pp_kind ~cfg:default_config
let term_to_string = pp_term ~cfg:default_config ~lvl:0
let typed_term_to_string = pp_typed_term ~cfg:default_config ~lvl:0
let xtor_to_string = pp_xtor ~cfg:default_config
let term_def_to_string = pp_term_def ~cfg:default_config
let typed_term_def_to_string = pp_typed_term_def ~cfg:default_config

(* ========================================================================= *)
(* Error Printing                                                            *)
(* ========================================================================= *)

(** Pretty-print a kind error *)
let pp_kind_error ?(cfg=default_config) (err: Types.MelcoreTypes.kind_error) : string =
  match err with
    Unbound_type_variable v ->
      "unbound type variable: " ^ pp_ident v
  | Unbound_meta_variable v ->
      "unbound meta variable: ?" ^ pp_ident v
  | Unknown_data_type p ->
      "unknown data type: " ^ pp_path p
  | Unknown_promoted_ctor (dec, ctor) ->
      "unknown promoted constructor: '" ^ pp_path dec ^ "." ^ pp_xtor_name ctor
  | Not_a_type_function (f, reason) ->
      pp_path f ^ " cannot be used in a type: " ^ reason
  | Not_a_promoted_type p ->
      "not a promoted type: " ^ pp_path p
  | Invalid_kind k ->
      "invalid kind: " ^ pp_typ ~cfg k
  | Kind_mismatch { expected; actual; in_type } ->
      "kind mismatch in " ^ pp_typ ~cfg in_type ^
      ": expected " ^ pp_kind ~cfg expected ^
      ", got " ^ pp_kind ~cfg actual
  | Arity_mismatch { kind; num_args } ->
      let kind_str = match kind with
          Some k -> pp_kind ~cfg k | None -> "<unknown>"
      in
      "arity mismatch: kind " ^ kind_str ^
      " applied to " ^ string_of_int num_args ^ " arguments"
  | Arrow_domain_not_typ t ->
      "arrow domain is not a type: " ^ pp_typ ~cfg t
  | Arrow_codomain_not_typ t ->
      "arrow codomain is not a type: " ^ pp_typ ~cfg t
  | Too_many_arguments { kind; extra_args } ->
      "too many arguments for kind " ^ pp_kind ~cfg kind ^
      ": extra args " ^
      String.concat ", " (List.map (pp_typ ~cfg) extra_args)

let kind_error_to_string = pp_kind_error ~cfg:default_config

(** Why a type is expected, as a note *)
let reason_to_string (why: reason) : string =
  match why with
    Result_declared -> "the definition declares this result type"
  | Annotated -> "an annotation gives this type"
  | Operand name -> "this is an operand of `" ^ name ^ "`"
  | Condition -> "this is the condition of an `if`"
  | Branches -> "all branches have the same type"
  | Argument (Some f, i) -> Printf.sprintf "this is argument %d of `%s`" i f
  | Argument (None, i) -> Printf.sprintf "this is argument %d of the call" i
  | Returned name -> "this is what `" ^ name ^ "` returns"

(** What a type check error reports: its code, what it says, where it is
    if it knows, and what may help. result_at is where the definition
    declares its result type. *)
let rec check_error_diagnostic ?(cfg=default_config) ?result_at
    (err: check_error) : Common.Diagnostic.t =
  let report ?labels ?notes ?help code message =
    Common.Diagnostic.make ?labels ?notes ?help ~code message in
  match err with
    Located (span, e) ->
      Common.Diagnostic.locate span (check_error_diagnostic ~cfg ?result_at e)
  | Reported d -> d
  | UnboundVariable v ->
      report "E0301" ("unbound variable: " ^ pp_ident v)
  | UnboundSymbol s ->
      report "E0301" ("unbound symbol: " ^ pp_path s)
  | UnboundDeclaration s ->
      report "E0301" ("unbound declaration: " ^ pp_path s)
  | UnboundXtor (dec, xtor) ->
      report "E0302"
        ("unbound constructor " ^ pp_xtor_name xtor ^ " in " ^ pp_path dec)
  | TypeMismatch { expected; actual; why } ->
      let message = "type mismatch: expected " ^ pp_typ ~cfg expected ^
        ", found " ^ pp_typ ~cfg actual in
      (match why, result_at with
        Result_declared, Some span ->
          report ~labels:[(span, "the declared result type")] "E0308" message
      | _ -> report ~notes:[reason_to_string why] "E0308" message)
  | ExpectedFun t ->
      report "E0310" ("expected function type, got " ^ pp_typ ~cfg t)
  | TooManyArguments { callee; takes; given; typ } ->
      let what = match callee with
          Some f -> "`" ^ f ^ "`" | None -> "what is called" in
      if takes = 0 then
        report "E0314"
          (what ^ " is not a function: its type is " ^ pp_typ ~cfg typ)
      else
        report "E0314"
          ~notes:[Printf.sprintf "after %d argument%s the result has type %s"
            takes (if takes = 1 then "" else "s") (pp_typ ~cfg typ)]
          (Printf.sprintf "too many arguments: %s takes %d, but %d are passed"
            what takes given)
  | ExpectedForall t ->
      report "E0311" ("expected forall type, got " ^ pp_typ ~cfg t)
  | ExpectedData t ->
      report "E0312" ("expected data type, got " ^ pp_typ ~cfg t)
  | ExpectedCodata t ->
      report "E0313" ("expected codata type, got " ^ pp_typ ~cfg t)
  | XtorArityMismatch { xtor; expected; got } ->
      report "E0320" ("constructor " ^ pp_xtor_name xtor ^
        " expects " ^ string_of_int expected ^ " arguments, got " ^
        string_of_int got)
  | TypeArgArityMismatch { xtor; expected; got } ->
      report "E0321" ("constructor " ^ pp_xtor_name xtor ^
        " expects " ^ string_of_int expected ^ " type arguments, got " ^
        string_of_int got)
  | NonExhaustive { dec; missing } ->
      report "E0330" ("non-exhaustive pattern match on " ^ pp_path dec ^
        ": missing " ^ String.concat ", " (List.map pp_xtor_name missing))
  | UnificationFailed (t1, t2) ->
      report "E0309"
        ("type mismatch: " ^ pp_typ ~cfg t1 ^ " ≠ " ^ pp_typ ~cfg t2)
  | StuckMatch { xtor; left; right } ->
      let waits_for = Types.MelcoreTypes.waits_for in
      let help = match waits_for left, waits_for right with
          Some v, _ | None, Some v ->
            Some ("match on a value whose type is indexed by " ^ pp_ident v ^
              " first")
        | None, None -> None in
      report ?help "E0331" ("cannot tell whether " ^ pp_xtor_name xtor ^
        " applies: " ^ pp_typ ~cfg left ^ " = " ^ pp_typ ~cfg right ^
        " is undecided")
  | EscapingTypeVar { var; typ } ->
      report ~help:"add a type annotation" "E0340"
        ("inferred type " ^ pp_typ ~cfg typ ^ " mentions type variable " ^
        pp_ident var ^ ", which is bound by a pattern and unknown outside \
        its branch")
  | EscapingBoundVar { var; typ } ->
      report "E0341"
        ("type " ^ pp_typ ~cfg typ ^ " would have to be known outside of the \
        function that takes " ^ pp_ident var ^ " as a type argument")
  | RefinedTypeEscapes { var; refined; typ } ->
      report ~help:"add a type annotation" "E0342"
        ("inferred type " ^ pp_typ ~cfg typ ^ " relies on " ^ pp_ident var ^
        " = " ^ pp_typ ~cfg refined ^ ", which only holds in one branch of a \
        match")
  | UnresolvedType t ->
      report ~help:"add a type annotation or a type argument" "E0350"
        ("cannot infer type " ^ pp_typ ~cfg t)
  | KindError ke ->
      report "E0360" ("kind error: " ^ pp_kind_error ~cfg ke)
  | UsageMismatch { var; declared = Common.Uses.Era; _ } ->
      report "E0403" ("erased variable " ^ pp_ident var ^ " must not be used")
  | UsageMismatch { var; uses = Common.Uses.Era; _ } ->
      report "E0402" ("linear variable " ^ pp_ident var ^
        " must be used exactly once, but is never used")
  | UsageMismatch { var; _ } ->
      report "E0401" ("linear variable " ^ pp_ident var ^
        " must be used exactly once, but is used more than once, not on \
        every path, or captured by an unrestricted object")
  | LinearField { dec; xtor } ->
      report ~help:"declare it with `data lin`" "E0410"
        ("data type " ^ pp_path dec ^ " is not linear, but constructor " ^
        pp_xtor_name xtor ^ " has a field of linear type")
  | UsageInstance { param; bound; arg; usage } ->
      let word = function
          Common.Uses.Era -> "erased"
        | Common.Uses.Lin -> "linear"
        | Common.Uses.Unr -> "unrestricted" in
      report "E0411" ("type parameter " ^ pp_ident param ^ " is " ^
        word bound ^ " and cannot be instantiated with the " ^ word usage ^
        " type " ^ pp_typ ~cfg arg)
  | LinearConstant t ->
      report ~help:"write `let f(): ..` and call it as `f()`" "E0412"
        ("a definition without parameters cannot have the linear type " ^
        pp_typ ~cfg t ^ ": it runs wherever it is mentioned")

let check_error_to_string (err: check_error) : string =
  (check_error_diagnostic err).message
