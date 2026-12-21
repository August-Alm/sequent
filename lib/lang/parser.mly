%{
  open Syntax
  open Common.External

  let span (first, last) = Common.Diagnostic.of_positions first last

  (* A node at the place between two positions *)
  let at positions node = { node; span = span positions }
%}

(* Token declarations *)
%token KW_FUN KW_LET KW_IN KW_MATCH KW_WITH KW_NEW KW_DATA KW_CODE KW_WHERE KW_END KW_TYPE
%token KW_LIN KW_UNR KW_ERA
%token KW_IF KW_THEN KW_ELSE KW_TRUE KW_FALSE KW_NOT
%token KW_ALLOC KW_FILL KW_UPDATE KW_COMPOSE KW_FINALIZE
%token KW_MODULE KW_STRUCT KW_SIG KW_SIGNATURE KW_FUNCTOR KW_OPEN KW_INCLUDE KW_VAL
%token KW_EXTERN
%token LPAREN RPAREN LBRACE RBRACE LBRACK RBRACK
%token ARROW LOLLI DBLARROW DBLLOLLI COLON SEMICOLON EQUAL STAR SLASH PERCENT PIPE PLUS MINUS AT COMMA
%token EQEQ LESS AMPAMP BARBAR AMP PIPEGT
%token KW_DO LETBANG RETURNBANG
%token <string> IDENT
%token <string> QIDENT
%token <int64> INT
%token <float> FLOAT
%token <string> STRING
%token EOF

(* Precedence and associativity - lowest to highest *)
%nonassoc DBLARROW DBLLOLLI (* lowest - lambda body extends as far right as possible *)
%nonassoc RETURNBANG     (* return! ..., as far right as possible too *)
%nonassoc KW_IN          (* let ... in ... *)
%nonassoc KW_THEN KW_ELSE (* if ... then ... else ... *)
%nonassoc KW_WITH KW_END (* match ... with ... *)
%left PIPEGT             (* t |> f |> g: below every other operator *)
%left BARBAR             (* disjunction *)
%left AMPAMP             (* conjunction *)
%left EQEQ               (* equality *)
%left LESS               (* order *)
%left PLUS MINUS         (* addition, subtraction *)
%left STAR SLASH PERCENT (* multiplication, division, remainder *)
%right ARROW LOLLI       (* type arrows *)
(* Start symbol *)
%start <Syntax.ast> main_expr
%start <Syntax.ast_typ> main_typ
%start <Syntax.ast_defs> main_defs

%%

main_expr:
  | e = expr EOF { e }

main_typ:
  | t = typ EOF { t }

main_defs:
  | defs = definitions EOF { defs }

(* A name where it is used: x, or M.N.x for a component of a module *)
%inline name:
  | x = IDENT { x }
  | x = QIDENT { x }

(* ===== KINDS ===== *)

(* Kinds support:
  - type (the base kind)
  - k1 -> k2 (arrow kinds)
  - name (promoted data type, e.g., nat)
  - name(k1)...(kN) (promoted constructor or data type applied to kind args)
*)

kind:
  | k1 = kind_app ARROW k2 = kind { AST_KArrow (k1, k2) }
  | k = kind_app { k }

kind_app:
  | k = kind_atom { k }
  | k = kind_app LPAREN arg = kind RPAREN
    { match k with
      | AST_KApp (name, args) -> AST_KApp (name, args @ [arg])
      | _ ->
          Common.Diagnostic.fail ~span:(span $loc) ~code:"E0111"
            "Invalid kind application: only a name takes arguments" }

kind_atom:
  | KW_TYPE { AST_KStar }
  | LPAREN k = kind RPAREN { k }
  | name = name { AST_KApp (name, []) }

(* ===== TYPES ===== *)

typ:
  | t1 = typ_app ARROW t2 = typ { at $loc (AST_TyFun (Common.Uses.Unr, t1, t2)) }
  | t1 = typ_app LOLLI t2 = typ { at $loc (AST_TyFun (Common.Uses.Lin, t1, t2)) }
  | x = type_binder t = typ { at $loc (AST_TyAll (x, t)) }
  | t = typ_app { t }

typ_app:
  | t = typ_atom { t }
  | t = typ_app LPAREN arg = typ RPAREN
    { at $loc (AST_TyApp (t, [arg])) }

typ_atom:
  | x = name { at $loc (AST_TyVar x) }
  | LPAREN t = typ RPAREN { t }
  | LPAREN KW_MODULE p = package RPAREN { at $loc (AST_TyPackage p) }

(* The signature of a module that is a value: S, or S with type t = a *)
package:
  | s = IDENT types = list(with_type) { (s, types) }

with_type:
  | KW_WITH KW_TYPE t = IDENT EQUAL ty = typ { (t, ty) }

(* ===== TERMS ===== *)

expr:
  | e = expr_app { e }
  | KW_FUN ty_args = type_args tm_args = term_args DBLARROW body = expr
    { at $loc (AST_Lam (Common.Uses.Unr, ty_args, tm_args, body)) }
  | KW_FUN ty_args = type_args tm_args = term_args DBLLOLLI body = expr
    { at $loc (AST_Lam (Common.Uses.Lin, ty_args, tm_args, body)) }
  | KW_LET x = IDENT EQUAL t = expr KW_IN u = expr
    { at $loc (AST_Let (at $loc(x) x, None, t, u)) }
  | KW_LET x = IDENT COLON ty = typ EQUAL t = expr KW_IN u = expr
    { at $loc (AST_Let (at $loc(x) x, Some ty, t, u)) }
  (* let module X = (val t: S) in u *)
  | KW_LET KW_MODULE x = IDENT EQUAL LPAREN KW_VAL t = expr COLON p = package RPAREN KW_IN u = expr
    { at $loc (AST_Unpack (x, t, p, u)) }
  (* let c(x)(y) = t in u: a match with the one clause c(x)(y) => u *)
  | KW_LET c = name LPAREN x = IDENT RPAREN xs = term_binders EQUAL t = expr KW_IN u = expr
    { at $loc (AST_Match (t,
        [(span ($startpos(c), $endpos(xs)), c, [], x :: xs, u)])) }
  (* let (x, y) = t in u. It begins as an unfold does, with any number of
    variables: only the @ or the in after t tells the two apart. *)
  | KW_LET LPAREN vars = separated_list(COMMA, IDENT) RPAREN EQUAL t = expr KW_IN u = expr
    { at $loc (AST_LetPair (vars, t, u)) }
  (* Monadic blocks: do M { let! x = t in return! u } *)
  | KW_DO m = name LBRACE t = expr RBRACE
    { at $loc (AST_Do (m, t)) }
  | LETBANG x = IDENT EQUAL t = expr KW_IN u = expr
    { at $loc (AST_LetBang (at $loc(x) x, None, t, u)) }
  | LETBANG x = IDENT COLON ty = typ EQUAL t = expr KW_IN u = expr
    { at $loc (AST_LetBang (at $loc(x) x, Some ty, t, u)) }
  (* let! c(x)(y) = t in u and let! (x, y) = t in u: what t gives is
    taken apart as by a let *)
  | LETBANG c = name LPAREN x = IDENT RPAREN xs = term_binders EQUAL t = expr KW_IN u = expr
    { at $loc (AST_LetBangMatch (t,
        (span ($startpos(c), $endpos(xs)), c, [], x :: xs, u))) }
  | LETBANG LPAREN vars = separated_list(COMMA, IDENT) RPAREN EQUAL t = expr KW_IN u = expr
    { at $loc (AST_LetBangPair (span ($startpos($2), $endpos($4)), vars, t, u)) }
  | RETURNBANG t = expr
    { at $loc (AST_ReturnBang t) }
  | t1 = expr op = binop t2 = expr
    { at $loc (AST_Binop (op, t1, t2)) }
  (* t |> f is f(t) *)
  | t = expr PIPEGT f = expr
    { at $loc (AST_App (f, t)) }
  | KW_MATCH t = expr KW_WITH LBRACE clauses = separated_list(SEMICOLON, clause) RBRACE
    { at $loc (AST_Match (t, clauses)) }
  | KW_NEW LBRACE clauses = separated_list(SEMICOLON, clause) RBRACE
    { at $loc (AST_New (None, clauses)) }
  | KW_NEW ty = typ LBRACE clauses = separated_list(SEMICOLON, clause) RBRACE
    { at $loc (AST_New (Some ty, clauses)) }
  | KW_IF LPAREN c = expr RPAREN KW_THEN t = expr KW_ELSE u = expr
    { at $loc (AST_If (c, t, u)) }
  (* Destination primitives - update keyword *)
  | KW_UPDATE t = expr KW_WITH LBRACE LPAREN d = IDENT RPAREN DBLARROW u = expr RBRACE
    { at $loc (AST_Update (t, d, u)) }

expr_app:
  | e = expr_atom { e }
  (* Function application: f(x) *)
  | f = expr_app LPAREN arg = expr RPAREN
    { at $loc (AST_App (f, arg)) }
  (* Application to unit: f() *)
  | f = expr_app LPAREN RPAREN
    { at $loc (AST_App (f, at ($startpos($2), $endpos($3)) AST_Unit)) }
  (* Type application: f{T} *)
  | f = expr_app LBRACE ty = typ RBRACE
    { at $loc (AST_Ins (f, ty)) }
  (* Destination primitives with higher precedence than regular function calls *)
  | KW_ALLOC LBRACE ty = typ RBRACE LPAREN RPAREN
    { at $loc (AST_Alloc ty) }
  | KW_FILL LPAREN d = expr RPAREN LPAREN t = expr RPAREN
    { at $loc (AST_Fill (d, t)) }
  | KW_COMPOSE LPAREN t = expr RPAREN LPAREN u = expr RPAREN
    { at $loc (AST_Compose (t, u)) }
  | KW_FINALIZE LPAREN t = expr RPAREN
    { at $loc (AST_Finalize t) }
  | KW_NOT LPAREN t = expr RPAREN
    { at $loc (AST_Unop (Not, t)) }
  (* Constructor/destructor with type args: Xtor{T1}{T2}(x)(y) *)
  | x = name ty_args = type_applications term_args = term_applications
    { 
      if ty_args = [] && term_args = [] then
        at $loc (AST_Var x)
      else
        at $loc (AST_Xtor (x, ty_args, term_args))
    }

expr_atom:
  | n = INT { at $loc (AST_Lit (IntVal n)) }
  | x = FLOAT { at $loc (AST_Lit (FloatVal x)) }
  | s = STRING { at $loc (AST_String s) }
  | KW_TRUE { at $loc (AST_Lit (BoolVal true)) }
  | KW_FALSE { at $loc (AST_Lit (BoolVal false)) }
  | x = name { at $loc (AST_Var x) }
  | AMP x = IDENT { at $loc (AST_Lent x) }
  | LPAREN RPAREN { at $loc AST_Unit }
  | LPAREN e = expr RPAREN { e }
  (* (t, u): a pair. More parts are taken here and refused later. *)
  | LPAREN t = expr COMMA ts = separated_nonempty_list(COMMA, expr) RPAREN
    { at $loc (AST_Tuple (t :: ts)) }
  (* The module M as a value: (module M: S) *)
  | LPAREN KW_MODULE m = name COLON p = package RPAREN { at $loc (AST_Pack (m, p)) }
  (* Unfold: let (di) = d @ ctor{ai} in t *)
  | KW_LET LPAREN dvars = separated_list(COMMA, IDENT) RPAREN EQUAL 
    d = expr AT ctor = name ty_args = type_applications KW_IN body = expr
    { at $loc (AST_Unfold (dvars, d, (at $loc(ctor) (AST_Var ctor), ty_args), body)) }

(* Type arguments: {T1}{T2}... *)
type_applications:
  | { [] }
  | LBRACE t = typ RBRACE rest = type_applications { t :: rest }

(* Inlined, so that each operator keeps its own precedence *)
%inline binop:
  | PLUS { Add }
  | MINUS { Sub }
  | STAR { Mul }
  | SLASH { Div }
  | PERCENT { Rem }
  | EQEQ { Eq }
  | LESS { Lt }
  | AMPAMP { And }
  | BARBAR { Or }

(* Term arguments: (x)(y)... *)
term_applications:
  | { [] }
  | LPAREN RPAREN rest = term_applications
    { at ($startpos($1), $endpos($2)) AST_Unit :: rest }
  | LPAREN e = expr RPAREN rest = term_applications { e :: rest }

(* Type parameters: {a}{b: k}{lin c}... *)
type_args:
  | { [] }
  | param = type_binder rest = type_args { param :: rest }

(* Type parameters for type aliases: (a: k) or (a) *)
type_alias_args:
  | { [] }
  | LPAREN param = type_param RPAREN rest = type_alias_args { param :: rest }

type_param:
  | x = IDENT { (x, None) }
  | x = IDENT COLON k = kind { (x, Some k) }

(* Usage: lin (exactly once), era (never), unr (any number, the default) *)
usage:
  | { Common.Uses.Unr }
  | u = written_usage { u }

written_usage:
  | KW_LIN { Common.Uses.Lin }
  | KW_UNR { Common.Uses.Unr }
  | KW_ERA { Common.Uses.Era }

(* A type variable where it is bound: {a}, {a: k}, {lin a}, {lin a: k}.
  The usage bounds the types it stands for: their values are used that way. *)
type_binder:
  | LBRACE param = type_param RBRACE { param }
  | LBRACE u = written_usage param = type_param RBRACE { type_binder u param }

(* Term parameters for lambdas *)
term_args:
  | { [] }
  | params = term_args_group rest = term_args { params @ rest }

term_args_group:
  | x = IDENT { [(at $loc x, None)] }
  | LPAREN x = IDENT COLON t = typ RPAREN { [(at $loc(x) x, Some t)] }

(* Pattern matching clauses *)
clause:
  | xtor = name ty_binders = type_binders tm_binders = term_binders DBLARROW body = expr
    { (span ($startpos(xtor), $endpos(tm_binders)), xtor, ty_binders,
       tm_binders, body) }

type_binders:
  | { [] }
  | LBRACE x = IDENT RBRACE rest = type_binders { x :: rest }

term_binders:
  | { [] }
  | LPAREN x = IDENT RPAREN rest = term_binders { x :: rest }

(* ===== TOP-LEVEL DEFINITIONS ===== *)

definitions:
  | { [] }
  | def = definition rest = definitions { def :: rest }

definition:
  | td = type_def { at $loc (AST_Type td) }
  | tm = term_def { at $loc (AST_Term tm) }
  | KW_MODULE name = IDENT EQUAL m = module_expr { at $loc (AST_Module (name, m)) }
  (* Sealing: outside, the module is what the signature says *)
  | KW_MODULE name = IDENT COLON s = module_type EQUAL m = module_expr
    { at $loc (AST_Module (name, AST_Seal (m, s))) }
  | KW_SIGNATURE name = IDENT EQUAL s = module_type { at $loc (AST_Signature (name, s)) }
  | KW_OPEN m = name { at $loc (AST_Open m) }
  | KW_INCLUDE m = IDENT { at $loc (AST_Include (m, [])) }

module_expr:
  | KW_STRUCT items = definitions KW_END { AST_Struct items }
  | KW_FUNCTOR LPAREN x = IDENT COLON s = module_type RPAREN DBLARROW
    m = module_expr
    { AST_Functor (x, s, m) }
  | m = module_app { m }

(* A module by name, or a functor applied to modules by name: F(M)(N) *)
module_app:
  | m = name { AST_ModPath m }
  | m = module_app LPAREN arg = name RPAREN { AST_Apply (m, arg) }

module_type:
  | name = IDENT { AST_SigName name }
  | KW_SIG specs = list(specification) KW_END { AST_Sig specs }
  | KW_FUNCTOR LPAREN x = IDENT COLON s = module_type RPAREN ARROW
    result = module_type
    { AST_FunctorType (x, s, result) }

specification:
  | td = type_def { AST_SpecType td }
  (* type [lin|unr|era] t: k, of kind type if none is given *)
  | KW_TYPE name = IDENT k = abstract_kind
    { AST_SpecType (AST_TyAbstract (name, Common.Uses.Unr, k)) }
  | KW_TYPE KW_LIN name = IDENT k = abstract_kind
    { AST_SpecType (AST_TyAbstract (name, Common.Uses.Lin, k)) }
  | KW_TYPE KW_UNR name = IDENT k = abstract_kind
    { AST_SpecType (AST_TyAbstract (name, Common.Uses.Unr, k)) }
  | KW_TYPE KW_ERA name = IDENT k = abstract_kind
    { AST_SpecType (AST_TyAbstract (name, Common.Uses.Era, k)) }
  | KW_VAL name = IDENT ty_args = type_args tm_args = term_def_args COLON ret = typ
    { AST_SpecVal
        { name = name
        ; name_span = span $loc(name)
        ; type_args = ty_args
        ; term_args = tm_args; return_type = ret } }
  | KW_MODULE name = IDENT COLON s = module_type { AST_SpecModule (name, s) }

abstract_kind:
  | { AST_KStar }
  | COLON k = kind { k }

(* Type definitions *)
type_def:
  (* type t(a: k)(b: k') = ty *)
  | KW_TYPE name = IDENT ty_args = type_alias_args EQUAL ty = typ
    { AST_TyAlias (name, ty_args, ty) }
  (* data [lin|unr|era] t: k where { xtor1; ...; xtorN } *)
  | KW_DATA u = usage name = IDENT COLON k = kind KW_WHERE LBRACE xtors = separated_list(SEMICOLON, xtor_decl) RBRACE
    { AST_TyData { name = name; usage = u; kind = k; clauses = xtors } }
  (* code [lin|unr|era] t: k where { xtor1; ...; xtorN } *)
  | KW_CODE u = usage name = IDENT COLON k = kind KW_WHERE LBRACE xtors = separated_list(SEMICOLON, xtor_decl) RBRACE
    { AST_TyCode { name = name; usage = u; kind = k; clauses = xtors } }

(* Constructor/destructor declaration: xtor: {a0: k0} ... {aM: kM} t0 -> .. -> tN *)
xtor_decl:
  | name = IDENT COLON ty_args = type_args ret = xtor_return_type
    { { name = name; type_args = ty_args; term_args = ret } }

xtor_return_type:
  | t = typ_app { [t] }
  | t = typ_app ARROW rest = xtor_return_type { t :: rest }

(* Term definitions: let f {a0: k0} ... {aM: kM} (x0: t0) ... (xN: tN) : ty = t *)
term_def:
  | KW_LET name = IDENT ty_args = type_args tm_args = term_def_args COLON ret = typ EQUAL body = expr
    { { name = name
      ; name_span = span $loc(name)
      ; type_args = ty_args
      ; term_args = tm_args; return_type = ret; body = body } }
  (* let extern f (x0: int) ... (xN: int) : int = "name", a function of C *)
  | KW_LET KW_EXTERN name = IDENT tm_args = term_def_args COLON ret = typ EQUAL symbol = STRING
    { { name = name
      ; name_span = span $loc(name)
      ; type_args = []
      ; term_args = tm_args; return_type = ret
      ; body = at $loc(symbol) (AST_Extern symbol) } }

term_def_args:
  | { [] }
  (* f() takes the unit, as the call f() passes it *)
  | LPAREN RPAREN rest = term_def_args
    { ("_", at ($startpos($1), $endpos($2)) (AST_TyVar "unit")) :: rest }
  | LPAREN x = IDENT COLON t = typ RPAREN rest = term_def_args { (x, t) :: rest }

%%
