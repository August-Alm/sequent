(** Main parsing interface *)

module Diagnostic = Common.Diagnostic

(* What a parser makes of the text of a lexer. The token that it cannot go
  on with is the place of a syntax error. *)
let run parser lexbuf =
  let provider = Lexer.provider lexbuf in
  try MenhirLib.Convert.Simplified.traditional2revised parser provider
  with Parser.Error ->
    let found = match Sedlexing.Utf8.lexeme lexbuf with
        "" -> "the end of the file" | lexeme -> "`" ^ lexeme ^ "`" in
    Diagnostic.fail ~span:(Lexer.here lexbuf) ~code:"E0110"
      ("Syntax error: " ^ found ^ " is not expected here")

(* Parse an expression from a string *)
let parse_expr_string ?file s =
  run Parser.main_expr (Lexer.from_string ?file s)

(* Parse a type from a string *)
let parse_typ_string ?file s =
  run Parser.main_typ (Lexer.from_string ?file s)

(* Parse an expression from a channel *)
let parse_expr_channel ?file ch =
  run Parser.main_expr (Lexer.from_channel ?file ch)

(* Parse a type from a channel *)
let parse_typ_channel ?file ch =
  run Parser.main_typ (Lexer.from_channel ?file ch)

(* Parse top-level definitions from a string *)
let parse_defs_string ?file s =
  run Parser.main_defs (Lexer.from_string ?file s)

(* Parse top-level definitions from a channel *)
let parse_defs_channel ?file ch =
  run Parser.main_defs (Lexer.from_channel ?file ch)
