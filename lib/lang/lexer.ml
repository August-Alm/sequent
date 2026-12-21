(** Sedlex-based lexer for the surface language *)

open Parser
module Diagnostic = Common.Diagnostic

(* The place of the text that was matched last *)
let here lexbuf : Diagnostic.span =
  let (first, last) = Sedlexing.lexing_positions lexbuf in
  Diagnostic.of_positions first last

let fail ?span lexbuf (code: string) (message: string) =
  Diagnostic.fail ~span:(Option.value span ~default:(here lexbuf)) ~code
    message

(* Unicode-aware sedlex lexer *)
let whitespace = [%sedlex.regexp? Plus (' ' | '\t' | '\r' | '\n')]
let digit = [%sedlex.regexp? '0'..'9']
let letter = [%sedlex.regexp? 'a'..'z' | 'A'..'Z']
let ident_char = [%sedlex.regexp? letter | digit | '_' | '\'']
let ident_start = [%sedlex.regexp? letter | '_']
let identifier = [%sedlex.regexp? ident_start, Star ident_char]
let integer = [%sedlex.regexp? Plus digit]
(* 1.5, 2.0e-3: with digits on both sides of the dot *)
let decimal = [%sedlex.regexp?
  Plus digit, '.', Plus digit, Opt (('e' | 'E'), Opt ('+' | '-'), Plus digit)]

(* Keywords *)
let keywords = [
  ("fun", KW_FUN);
  ("let", KW_LET);
  ("in", KW_IN);
  ("do", KW_DO);
  ("match", KW_MATCH);
  ("with", KW_WITH);
  ("new", KW_NEW);
  ("data", KW_DATA);
  ("code", KW_CODE);
  ("where", KW_WHERE);
  ("end", KW_END);
  ("type", KW_TYPE);
  ("lin", KW_LIN);
  ("unr", KW_UNR);
  ("era", KW_ERA);
  ("if", KW_IF);
  ("then", KW_THEN);
  ("else", KW_ELSE);
  ("true", KW_TRUE);
  ("false", KW_FALSE);
  ("not", KW_NOT);
  ("alloc", KW_ALLOC);
  ("fill", KW_FILL);
  ("update", KW_UPDATE);
  ("compose", KW_COMPOSE);
  ("finalize", KW_FINALIZE);
  ("module", KW_MODULE);
  ("val", KW_VAL);
  ("struct", KW_STRUCT);
  ("sig", KW_SIG);
  ("signature", KW_SIGNATURE);
  ("functor", KW_FUNCTOR);
  ("open", KW_OPEN);
  ("include", KW_INCLUDE);
  ("extern", KW_EXTERN);
]

let keyword_table =
  let tbl = Hashtbl.create (List.length keywords) in
  List.iter (fun (k, v) -> Hashtbl.add tbl k v) keywords;
  tbl

(* Main lexer function. opened is set to where a token starts that is not
  matched in one piece. *)
let rec token (opened: Lexing.position option ref) lexbuf =
  let token = token opened in
  match%sedlex lexbuf with
    whitespace -> token lexbuf
  | "(*" -> comment (here lexbuf) lexbuf; token lexbuf
  | "---" -> line_comment lexbuf; token lexbuf
  | "->" -> ARROW
  (* -o and =o are no tokens in front of an identifier: n -offset, x =other *)
  | "-o", ident_char -> Sedlexing.rollback lexbuf; operator lexbuf
  | "-o" -> LOLLI
  | "-" -> MINUS
  | "=>" -> DBLARROW
  | "=o", ident_char -> Sedlexing.rollback lexbuf; operator lexbuf
  | "=o" -> DBLLOLLI
  | "(" -> LPAREN
  | ")" -> RPAREN
  | "{" -> LBRACE
  | "}" -> RBRACE
  | "[" -> LBRACK
  | "]" -> RBRACK
  | ":" -> COLON
  | "==" -> EQEQ
  | "=" -> EQUAL
  | "<" -> LESS
  | "&&" -> AMPAMP
  | "&" -> AMP
  | "||" -> BARBAR
  | "|>" -> PIPEGT
  | "+" -> PLUS
  | "*" -> STAR
  | "/" -> SLASH
  | "%" -> PERCENT
  | "|" -> PIPE
  | ";" -> SEMICOLON
  | "@" -> AT
  | "," -> COMMA
  | "let!" -> LETBANG
  | "return!" -> RETURNBANG
  | decimal -> FLOAT (float_of_string (Sedlexing.Utf8.lexeme lexbuf))
  | integer ->
      let s = Sedlexing.Utf8.lexeme lexbuf in
      INT (Int64.of_string s)
  | '"' ->
      opened := Some (fst (Sedlexing.lexing_positions lexbuf));
      string (here lexbuf) (Buffer.create 16) lexbuf
  (* M.N.x, without spaces: a component of a module *)
  | identifier, Plus ('.', identifier) ->
      QIDENT (Sedlexing.Utf8.lexeme lexbuf)
  | identifier ->
      let s = Sedlexing.Utf8.lexeme lexbuf in
      (try Hashtbl.find keyword_table s
       with Not_found -> IDENT s)
  | eof -> EOF
  | any ->
      fail lexbuf "E0101"
        ("Unexpected character '" ^ Sedlexing.Utf8.lexeme lexbuf ^ "'")
  | _ -> fail lexbuf "E0101" "Unexpected character"

(* The operator that starts what looked like -o or =o *)
and operator lexbuf =
  match%sedlex lexbuf with
    "-" -> MINUS
  | "=" -> EQUAL
  | _ -> failwith "Unexpected in operator"

(* The bytes of a string up to its closing quote, on one line. What is not
  ASCII is there in UTF-8. quote is where the string opens. *)
and string (quote: Diagnostic.span) buf lexbuf =
  let string = string quote in
  let escaped c = Buffer.add_char buf c; string buf lexbuf in
  match%sedlex lexbuf with
    '"' -> STRING (Buffer.contents buf)
  | "\\n" -> escaped '\n'
  | "\\t" -> escaped '\t'
  | "\\r" -> escaped '\r'
  | "\\0" -> escaped '\000'
  | "\\\\" -> escaped '\\'
  | "\\\"" -> escaped '"'
  | '\\', any ->
      fail lexbuf "E0102"
        ("Unknown escape in a string: " ^ Sedlexing.Utf8.lexeme lexbuf)
  | '\n' | eof ->
      fail ~span:quote lexbuf "E0103"
        "Unterminated string: it has to close on the line where it opens"
  | any ->
      Buffer.add_string buf (Sedlexing.Utf8.lexeme lexbuf);
      string buf lexbuf
  | _ -> failwith "Unexpected in string"

(* Handle nested comments. opening is where the comment opens. *)
and comment (opening: Diagnostic.span) lexbuf =
  match%sedlex lexbuf with
    "(*" -> comment (here lexbuf) lexbuf; comment opening lexbuf
  | "*)" -> ()
  | eof -> fail ~span:opening lexbuf "E0104" "Unterminated comment"
  | any -> comment opening lexbuf
  | _ -> failwith "Unexpected in comment"

(* Handle line comments *)
and line_comment lexbuf =
  match%sedlex lexbuf with
    '\n' -> ()
  | eof -> ()
  | any -> line_comment lexbuf
  | _ -> ()

(* Create a lexer from a string. file names it in the places of its text. *)
let from_string ?(file = "") s =
  let lexbuf = Sedlexing.Utf8.from_string s in
  Sedlexing.set_filename lexbuf file;
  lexbuf

(* Create a lexer from a channel *)
let from_channel ?(file = "") ch =
  let lexbuf = Sedlexing.Utf8.from_channel ch in
  Sedlexing.set_filename lexbuf file;
  lexbuf

(* Token stream for parser *)
let provider lexbuf =
  let opened = ref None in
  fun () ->
    opened := None;
    let tok = token opened lexbuf in
    let (start_pos, end_pos) = Sedlexing.lexing_positions lexbuf in
    (tok, Option.value !opened ~default:start_pos, end_pos)
