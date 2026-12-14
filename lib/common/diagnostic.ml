(**
  module: Common.Diagnostic
  description: What the compiler tells its user about a program it rejects.

  Every stage reports in this one form. A stage says what is wrong, where,
  and what may help; how that is shown is decided here.
*)

(* Line and column of a character, both counted from 1 *)
type pos = { line: int; column: int }

(* The characters of a file from first up to last, which is not one of them *)
type span = { file: string; first: pos; last: pos }

(* Who is at fault: the program, or the compiler itself *)
type blame = Program | Compiler

type t =
  { blame: blame
  (* E0301: names the kind of error, also when its wording changes *)
  ; code: string
  ; message: string
  ; span: span option
  (* The definition it is in, as the source names it *)
  ; definition: string option
  (* Other places that explain it, each with what it shows *)
  ; labels: (span * string) list
  ; notes: string list
  (* What could be meant instead *)
  ; help: string option
  }

exception Error of t list

let make ?span ?definition ?(labels = []) ?(notes = []) ?help ~(code: string)
    (message: string) : t =
  { blame = Program; code; message; span; definition; labels; notes; help }

let fail ?span ?definition ?labels ?notes ?help ~(code: string)
    (message: string) =
  raise (Error [make ?span ?definition ?labels ?notes ?help ~code message])

(* A stage of the compiler failed on a program that the checks accepted *)
let internal ?span ?definition ?(notes = []) ~(stage: string)
    (message: string) : t =
  { blame = Compiler; code = "E0900"; message = stage ^ ": " ^ message
  ; span; definition; labels = []
  ; notes = notes @ ["this is a fault of the compiler, not of the program"]
  ; help = None
  }

(* The innermost place that knows where it is says so: a place that is
  already there stays *)
let locate (span: span) (d: t) : t =
  match d.span with None -> { d with span = Some span } | Some _ -> d

let within (definition: string) (d: t) : t =
  match d.definition with
    None -> { d with definition = Some definition } | Some _ -> d

(* What f reports without a place is at span *)
let located (span: span) (f: unit -> 'a) : 'a =
  try f () with Error ds -> raise (Error (List.map (locate span) ds))

let of_positions (first: Lexing.position) (last: Lexing.position) : span =
  let pos (p: Lexing.position) =
    { line = p.pos_lnum; column = p.pos_cnum - p.pos_bol + 1 } in
  { file = first.pos_fname; first = pos first; last = pos last }

(* From the start of one span to the end of another *)
let join (s1: span) (s2: span) : span = { s1 with last = s2.last }

(* ===== Suggestions ===== *)

(* Insertions, deletions, replacements and swaps of neighbours that turn
  one name into the other *)
let distance (a: string) (b: string) : int =
  let n = String.length a and m = String.length b in
  let d = Array.make_matrix (n + 1) (m + 1) 0 in
  for i = 0 to n do d.(i).(0) <- i done;
  for j = 0 to m do d.(0).(j) <- j done;
  for i = 1 to n do
    for j = 1 to m do
      let cost = if a.[i - 1] = b.[j - 1] then 0 else 1 in
      d.(i).(j) <- min (min (d.(i - 1).(j) + 1) (d.(i).(j - 1) + 1))
        (d.(i - 1).(j - 1) + cost);
      if i > 1 && j > 1 && a.[i - 1] = b.[j - 2] && a.[i - 2] = b.[j - 1] then
        d.(i).(j) <- min d.(i).(j) (d.(i - 2).(j - 2) + 1)
    done
  done;
  d.(n).(m)

(* The candidate that a name most likely is a misspelling of, if one is
  close enough *)
let suggest (name: string) (candidates: string list) : string option =
  let limit = max 1 (String.length name / 3) in
  List.filter_map (fun c ->
    let d = distance name c in
    if c <> name && d <= limit && d < String.length name then Some (d, c)
    else None
  ) candidates
  |> List.sort_uniq compare
  |> function (_, c) :: _ -> Some c | [] -> None

let did_you_mean (name: string) (candidates: string list) : string option =
  Option.map (fun c -> "did you mean `" ^ c ^ "`?") (suggest name candidates)

(* ===== Rendering ===== *)

let place (s: span) : string =
  Printf.sprintf "%s:%d:%d" s.file s.first.line s.first.column

(* Code, place and message on one line *)
let brief (d: t) : string =
  d.code ^ " "
  ^ (match d.span with Some s -> place s ^ ": " | None -> "")
  ^ d.message

(* Characters of a line of UTF-8 text *)
let characters (s: string) : int =
  String.fold_left (fun n c ->
    if Char.code c land 0xC0 = 0x80 then n else n + 1) 0 s

(* The diagnostic as the user reads it. source gives the text of a file, if
  it is at hand: the line of each place is then shown with the place marked. *)
let render ?(source: string -> string option = fun _ -> None) (d: t)
    : string =
  let buf = Buffer.create 256 in
  let line fmt =
    Printf.ksprintf (fun s ->
      Buffer.add_string buf s; Buffer.add_char buf '\n') fmt in
  line "%s[%s]: %s"
    (match d.blame with Program -> "error" | Compiler -> "internal error")
    d.code d.message;
  let spans = Option.to_list d.span @ List.map fst d.labels in
  let width = List.fold_left (fun w (s: span) ->
    max w (String.length (string_of_int s.first.line))) 1 spans in
  let pad = String.make width ' ' in
  (match d.span, d.definition with
    Some s, Some def -> line "%s--> %s, in %s" pad (place s) def
  | Some s, None -> line "%s--> %s" pad (place s)
  | None, Some def -> line "%s--> in %s" pad def
  | None, None -> ());
  let text_of (s: span) : string option =
    Option.bind (source s.file) (fun content ->
      List.nth_opt (String.split_on_char '\n' content) (s.first.line - 1)) in
  (* The line with the span marked under it. A span that goes on is marked
    to the end of its first line. A line is shown once for the marks that
    follow each other on it. *)
  let shown = ref None in
  let snippet (s: span) (mark: char) (says: string) (text: string) =
    let text = String.map (function '\t' | '\r' -> ' ' | c -> c) text in
    let stop =
      if s.last.line = s.first.line then s.last.column
      else characters text + 1 in
    if !shown <> Some (s.file, s.first.line) then begin
      line "%s |" pad;
      line "%*d | %s" width s.first.line text
    end;
    shown := Some (s.file, s.first.line);
    line "%s | %s%s%s" pad (String.make (max 0 (s.first.column - 1)) ' ')
      (String.make (max 1 (stop - s.first.column)) mark)
      (if says = "" then "" else " " ^ says)
  in
  Option.iter (fun s -> Option.iter (snippet s '^' "") (text_of s)) d.span;
  List.iter (fun ((s: span), says) ->
    match text_of s with
      Some text ->
        if Option.map (fun (p: span) -> p.file) d.span <> Some s.file then
          line "%s::: %s" pad (place s);
        snippet s '-' says text
    | None -> line "%s = note: %s: %s" pad (place s) says
  ) d.labels;
  List.iter (line "%s = note: %s" pad) d.notes;
  Option.iter (line "%s = help: %s" pad) d.help;
  String.trim (Buffer.contents buf)

let render_all ?source (ds: t list) : string =
  String.concat "\n\n" (List.map (render ?source) ds)

(* ===== For tools ===== *)

let span_to_json (s: span) : Json.t =
  let pos (p: pos) =
    Json.Object [("line", Json.Int p.line); ("column", Json.Int p.column)] in
  Json.Object
    [("file", Json.String s.file); ("first", pos s.first); ("last", pos s.last)]

(* All of a report, and what render prints for it *)
let to_json ?source (d: t) : Json.t =
  let optional f = function Some x -> f x | None -> Json.Null in
  let text s = Json.String s in
  Json.Object
    [ ("severity", text (match d.blame with
        Program -> "error" | Compiler -> "internal error"))
    ; ("code", text d.code)
    ; ("message", text d.message)
    ; ("span", optional span_to_json d.span)
    ; ("definition", optional text d.definition)
    ; ("labels", Json.List (List.map (fun (s, says) ->
        Json.Object [("span", span_to_json s); ("message", text says)]
      ) d.labels))
    ; ("notes", Json.List (List.map text d.notes))
    ; ("help", optional text d.help)
    ; ("rendered", text (render ?source d))
    ]
