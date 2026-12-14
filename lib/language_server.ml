(**
  module: Language_server
  description: What an editor is told about the documents it has open.

  The messages are those of the Language Server Protocol, as JSON values:
  reading and writing them is left to the caller. A document is checked as
  the last file of a program that begins with the library files, or, if it
  is one of the files that the libraries are made of, as part of those.
*)

module Json = Common.Json
module Diagnostic = Common.Diagnostic

(* How far a document is checked: by the type check alone while it is
  written, by all checks when it is opened or saved *)
type depth = Front | Whole

type state =
  (* What a library file is relative to *)
  { root: string
  (* The files that every program begins with *)
  ; libraries: string list
  (* The open files, each with its text *)
  ; documents: (string * string) list
  (* The documents that are to be checked *)
  ; pending: (string * depth) list
  (* For each checked document, the files that its check had reports for *)
  ; reported: (string * string list) list
  ; shutdown: bool
  }

let absolute (root: string) (file: string) : string =
  if Filename.is_relative file then Filename.concat root file else file

let start ?(root = "") (libraries: string list) : state =
  { root; libraries = List.map (absolute root) libraries; documents = []
  ; pending = []; reported = []; shutdown = false
  }

(* ===== Files and their names ===== *)

let path_of_uri (uri: string) : string =
  let rest =
    if String.starts_with ~prefix:"file://" uri
    then String.sub uri 7 (String.length uri - 7) else uri in
  let n = String.length rest in
  let buf = Buffer.create n in
  let rec go i =
    if i < n then
      match rest.[i] with
        '%' when i + 2 < n ->
          (match int_of_string_opt ("0x" ^ String.sub rest (i + 1) 2) with
            Some code -> Buffer.add_char buf (Char.chr code); go (i + 3)
          | None -> Buffer.add_char buf '%'; go (i + 1))
      | c -> Buffer.add_char buf c; go (i + 1)
  in
  go 0;
  Buffer.contents buf

let uri_of_path (path: string) : string =
  let buf = Buffer.create (String.length path + 8) in
  Buffer.add_string buf "file://";
  String.iter (function
      ('a'..'z' | 'A'..'Z' | '0'..'9' | '/' | '-' | '.' | '_' | '~') as c ->
        Buffer.add_char buf c
    | c -> Buffer.add_string buf (Printf.sprintf "%%%02X" (Char.code c))
  ) path;
  Buffer.contents buf

(* The text of a file: what the editor has, if it has the file open *)
let text (state: state) ~(disk: string -> (string, string) result)
    (file: string) : (string, string) result =
  match List.assoc_opt file state.documents with
    Some text -> Ok text | None -> disk file

(* ===== Reports as the protocol has them ===== *)

(* The protocol counts a line in units of UTF-16: the units of its first
  characters *)
let utf16_units (line: string) (characters: int) : int =
  let rec go i left units =
    if left <= 0 || i >= String.length line then units
    else
      let c = Char.code line.[i] in
      (* A byte that goes on with a character is not one *)
      if c land 0xC0 = 0x80 then go (i + 1) left units
      else go (i + 1) (left - 1) (units + if c >= 0xF0 then 2 else 1)
  in
  go 0 characters 0

let range ~(line_of: string -> int -> string) (s: Diagnostic.span) : Json.t =
  let units (p: Diagnostic.pos) (characters: int) =
    utf16_units (line_of s.file p.line) characters in
  let position (p: Diagnostic.pos) (character: int) =
    Json.Object
      [("line", Json.Int (p.line - 1)); ("character", Json.Int character)] in
  let first = units s.first (s.first.column - 1) in
  let last = units s.last (s.last.column - 1) in
  (* An editor shows nothing at an empty range: it gets the character at
    the place, or the one before it at the end of a line *)
  let (first, last) =
    if s.first.line <> s.last.line || last > first then (first, last)
    else if first >= units s.first max_int && s.first.column > 1 then
      (units s.first (s.first.column - 2), first)
    else (first, first + 1) in
  Json.Object [("start", position s.first first); ("end", position s.last last)]

(* A report at a place of a file. Its notes and help are part of what it
  says; the other places it has are told as related to it. *)
let diagnostic ~(line_of: string -> int -> string) (d: Diagnostic.t)
    (span: Diagnostic.span) : Json.t =
  let message = String.concat "\n" (
    d.message :: List.map (fun note -> "note: " ^ note) d.notes
    @ (match d.help with Some help -> ["help: " ^ help] | None -> [])) in
  Json.Object
    [ ("range", range ~line_of span)
    ; ("severity", Json.Int 1)
    ; ("code", Json.String d.code)
    ; ("source", Json.String "melcore")
    ; ("message", Json.String message)
    ; ("relatedInformation", Json.List (List.map (fun ((s: Diagnostic.span), says) ->
        Json.Object
          [ ("location", Json.Object
              [ ("uri", Json.String (uri_of_path s.file))
              ; ("range", range ~line_of s) ])
          ; ("message", Json.String says) ]) d.labels))
    ]

let notification (name: string) (params: Json.t) : Json.t =
  Json.Object
    [ ("jsonrpc", Json.String "2.0"); ("method", Json.String name)
    ; ("params", params) ]

(* ===== Checking ===== *)

(* The files that the libraries are made of: they and what they include *)
let library_files (state: state) ~(disk: string -> (string, string) result)
    : string list =
  let read_files = ref [] in
  let read file = read_files := file :: !read_files; text state ~disk file in
  List.iter (fun library ->
    ignore (Pipeline.LangStage.load ~read [] library)) state.libraries;
  !read_files

(* Check a document: what is to be published for it, and for the other
  files that its check has or had reports for *)
let check_document (state: state) ~(disk: string -> (string, string) result)
    ~(of_libraries: string list) ((document, depth): string * depth)
    : state * Json.t list =
  let read = text state ~disk in
  let files =
    if List.mem document of_libraries then state.libraries
    else state.libraries @ [document] in
  let reports = match depth with
      Front -> Pipeline.Check.front ~read files
    | Whole -> Pipeline.Check.whole ~read files in
  (* A report without a place is at the start of the document *)
  let placed = List.map (fun (d: Diagnostic.t) ->
    let span = match d.span with
        Some span -> span
      | None ->
          { Diagnostic.file = document; first = { line = 1; column = 1 }
          ; last = { line = 1; column = 2 } } in
    (span.file, (d, span))) reports in
  let with_reports = List.sort_uniq compare (List.map fst placed) in
  let before =
    Option.value (List.assoc_opt document state.reported) ~default:[] in
  let lines : (string * string array) list ref = ref [] in
  let line_of file line =
    let of_file = match List.assoc_opt file !lines with
        Some of_file -> of_file
      | None ->
          let of_file = match read file with
              Ok text -> Array.of_list (String.split_on_char '\n' text)
            | Error _ -> [||] in
          lines := (file, of_file) :: !lines;
          of_file in
    if line >= 1 && line <= Array.length of_file then of_file.(line - 1)
    else "" in
  let publish file =
    notification "textDocument/publishDiagnostics" (Json.Object
      [ ("uri", Json.String (uri_of_path file))
      ; ("diagnostics", Json.List (List.filter_map (fun (in_file, (d, span)) ->
          if in_file = file then Some (diagnostic ~line_of d span) else None
        ) placed)) ]) in
  ({ state with reported =
       (document, with_reports) :: List.remove_assoc document state.reported },
   List.map publish
     (List.sort_uniq compare (document :: with_reports @ before)))

(* Check the documents that are to be checked: the messages to send *)
let check (state: state) ~(disk: string -> (string, string) result)
    : state * Json.t list =
  if state.pending = [] then (state, [])
  else
    let of_libraries = library_files state ~disk in
    let pending = List.rev state.pending in
    List.fold_left (fun (state, sent) document ->
      let (state, messages) =
        check_document state ~disk ~of_libraries document in
      (state, sent @ messages)
    ) ({ state with pending = [] }, []) pending

(* ===== Messages ===== *)

(* A document is to be checked, as far as the deepest check asked for *)
let to_check (state: state) (document: string) (depth: depth) : state =
  let depth = match List.assoc_opt document state.pending with
      Some Whole -> Whole | _ -> depth in
  { state with pending =
      (document, depth) :: List.remove_assoc document state.pending }

let is_exit (message: Json.t) : bool =
  Json.string_of (Json.member "method" message) = Some "exit"

(* What a message of the editor changes, and the answer to it if it asks
  for one. The documents it touches are checked by check. *)
let handle (state: state) (message: Json.t) : state * Json.t list =
  let id = Json.member "id" message in
  let params = Json.member "params" message in
  let reply (fields: (string * Json.t) list) =
    [Json.Object ([("jsonrpc", Json.String "2.0"); ("id", id)] @ fields)] in
  let document () =
    Option.map path_of_uri
      (Json.string_of (Json.member "uri" (Json.member "textDocument" params)))
  in
  let with_text (text: Json.t) (depth: depth) =
    match document (), Json.string_of text with
      Some file, Some text ->
        to_check { state with documents =
          (file, text) :: List.remove_assoc file state.documents } file depth
    | _ -> state in
  match Json.string_of (Json.member "method" message) with
    Some "initialize" ->
      let root = match Json.string_of (Json.member "rootUri" params),
                       Json.string_of (Json.member "rootPath" params) with
          Some uri, _ -> path_of_uri uri
        | None, Some path -> path
        | None, None -> state.root in
      let libraries =
        match Json.member "libraries"
                (Json.member "initializationOptions" params) with
          Json.List files ->
            List.map (absolute root) (List.filter_map Json.string_of files)
        | _ -> state.libraries in
      ({ state with root; libraries },
       reply [("result", Json.Object
         [ ("capabilities", Json.Object
             [ ("textDocumentSync", Json.Object
                 [ ("openClose", Json.Bool true)
                 (* The whole text with every change *)
                 ; ("change", Json.Int 1)
                 ; ("save", Json.Bool true) ]) ])
         ; ("serverInfo", Json.Object [("name", Json.String "melcore")]) ])])
  | Some "shutdown" ->
      ({ state with shutdown = true }, reply [("result", Json.Null)])
  | Some "textDocument/didOpen" ->
      (with_text (Json.member "text" (Json.member "textDocument" params)) Whole,
       [])
  | Some "textDocument/didChange" ->
      (match List.rev (Json.list_of (Json.member "contentChanges" params)) with
        last :: _ -> (with_text (Json.member "text" last) Front, [])
      | [] -> (state, []))
  | Some "textDocument/didSave" ->
      (match document () with
        Some file when List.mem_assoc file state.documents ->
          (to_check state file Whole, [])
      | _ -> (state, []))
  (* What the document had reports for is cleared *)
  | Some "textDocument/didClose" ->
      (match document () with
        Some file ->
          let cleared = List.sort_uniq compare (file ::
            Option.value (List.assoc_opt file state.reported) ~default:[]) in
          ({ state with
             documents = List.remove_assoc file state.documents
           ; pending = List.remove_assoc file state.pending
           ; reported = List.remove_assoc file state.reported
           },
           List.map (fun file ->
             notification "textDocument/publishDiagnostics" (Json.Object
               [ ("uri", Json.String (uri_of_path file))
               ; ("diagnostics", Json.List []) ])) cleared)
      | None -> (state, []))
  (* A request that is not known is answered so; a notification is not *)
  | Some name when id <> Json.Null ->
      (state, reply [("error", Json.Object
        [ ("code", Json.Int (-32601))
        ; ("message", Json.String ("No such method: " ^ name)) ])])
  | _ -> (state, [])
