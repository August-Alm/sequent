(**
  module: Common.Json
  description: JSON values, as text and from text.
*)

type t =
    Null
  | Bool of bool
  | Int of int
  | Float of float
  | String of string
  | List of t list
  | Object of (string * t) list

(* The field of an object, Null if it has none or is no object *)
let member (name: string) (json: t) : t =
  match json with
    Object fields -> Option.value (List.assoc_opt name fields) ~default:Null
  | _ -> Null

let string_of (json: t) : string option =
  match json with String s -> Some s | _ -> None

let int_of (json: t) : int option =
  match json with
    Int n -> Some n | Float x -> Some (int_of_float x) | _ -> None

let list_of (json: t) : t list =
  match json with List items -> items | _ -> []

(* ===== To text ===== *)

let escaped (s: string) : string =
  let buf = Buffer.create (String.length s + 2) in
  Buffer.add_char buf '"';
  String.iter (function
      '"' -> Buffer.add_string buf "\\\""
    | '\\' -> Buffer.add_string buf "\\\\"
    | '\n' -> Buffer.add_string buf "\\n"
    | '\r' -> Buffer.add_string buf "\\r"
    | '\t' -> Buffer.add_string buf "\\t"
    | c when Char.code c < 0x20 ->
        Buffer.add_string buf (Printf.sprintf "\\u%04x" (Char.code c))
    | c -> Buffer.add_char buf c) s;
  Buffer.add_char buf '"';
  Buffer.contents buf

let rec to_string (json: t) : string =
  match json with
    Null -> "null"
  | Bool b -> string_of_bool b
  | Int n -> string_of_int n
  | Float x -> Printf.sprintf "%.17g" x
  | String s -> escaped s
  | List items -> "[" ^ String.concat "," (List.map to_string items) ^ "]"
  | Object fields ->
      "{" ^ String.concat "," (List.map (fun (name, value) ->
        escaped name ^ ":" ^ to_string value) fields) ^ "}"

(* ===== From text ===== *)

exception Malformed of string

(* The value that a text is. What is not ASCII is taken as UTF-8, and an
  escape \uXXXX becomes UTF-8. *)
let of_string (text: string) : t =
  let n = String.length text in
  let pos = ref 0 in
  let fail what =
    raise (Malformed (Printf.sprintf "%s at character %d" what !pos)) in
  let peek () = if !pos < n then text.[!pos] else '\000' in
  let rec skip () =
    match peek () with
      ' ' | '\t' | '\n' | '\r' when !pos < n -> incr pos; skip ()
    | _ -> () in
  let expect (word: string) (value: t) : t =
    let len = String.length word in
    if !pos + len <= n && String.sub text !pos len = word
    then (pos := !pos + len; value)
    else fail ("expected " ^ word) in
  let hex4 () : int =
    if !pos + 4 > n then fail "short \\u escape";
    let code =
      try int_of_string ("0x" ^ String.sub text !pos 4)
      with Failure _ -> fail "bad \\u escape" in
    pos := !pos + 4;
    code in
  let string () : string =
    let buf = Buffer.create 16 in
    incr pos;
    let rec go () =
      if !pos >= n then fail "unterminated string";
      let c = text.[!pos] in
      incr pos;
      match c with
        '"' -> Buffer.contents buf
      | '\\' ->
          let e = peek () in
          incr pos;
          (match e with
            'n' -> Buffer.add_char buf '\n'
          | 't' -> Buffer.add_char buf '\t'
          | 'r' -> Buffer.add_char buf '\r'
          | 'b' -> Buffer.add_char buf '\b'
          | 'f' -> Buffer.add_char buf '\012'
          | 'u' ->
              let code = hex4 () in
              (* Two escapes for a character beyond the first 65536 *)
              let code =
                if code >= 0xD800 && code < 0xDC00 && !pos + 6 <= n
                   && text.[!pos] = '\\' && text.[!pos + 1] = 'u' then begin
                  pos := !pos + 2;
                  0x10000 + ((code - 0xD800) lsl 10) + (hex4 () - 0xDC00)
                end else code in
              Buffer.add_utf_8_uchar buf
                (if Uchar.is_valid code then Uchar.of_int code else Uchar.rep)
          | c -> Buffer.add_char buf c);
          go ()
      | c -> Buffer.add_char buf c; go ()
    in
    go () in
  let number () : t =
    let start = !pos in
    let part c =
      (c >= '0' && c <= '9') || c = '-' || c = '+' || c = '.' || c = 'e'
      || c = 'E' in
    while !pos < n && part text.[!pos] do incr pos done;
    let s = String.sub text start (!pos - start) in
    match int_of_string_opt s with
      Some i -> Int i
    | None ->
        (match float_of_string_opt s with
          Some x -> Float x | None -> fail "bad number") in
  let rec value () : t =
    skip ();
    match peek () with
      '{' ->
        incr pos;
        skip ();
        if peek () = '}' then (incr pos; Object [])
        else
          let rec fields acc =
            skip ();
            if peek () <> '"' then fail "expected a field name";
            let name = string () in
            skip ();
            if peek () <> ':' then fail "expected :";
            incr pos;
            let v = value () in
            skip ();
            match peek () with
              ',' -> incr pos; fields ((name, v) :: acc)
            | '}' -> incr pos; Object (List.rev ((name, v) :: acc))
            | _ -> fail "expected , or }"
          in
          fields []
    | '[' ->
        incr pos;
        skip ();
        if peek () = ']' then (incr pos; List [])
        else
          let rec items acc =
            let v = value () in
            skip ();
            match peek () with
              ',' -> incr pos; items (v :: acc)
            | ']' -> incr pos; List (List.rev (v :: acc))
            | _ -> fail "expected , or ]"
          in
          items []
    | '"' -> String (string ())
    | 't' -> expect "true" (Bool true)
    | 'f' -> expect "false" (Bool false)
    | 'n' -> expect "null" Null
    | _ -> number ()
  in
  let json = value () in
  skip ();
  if !pos < n then fail "text after the value";
  json
