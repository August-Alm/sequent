(**
  The language server for Melcore, for an editor that speaks the Language
  Server Protocol over the standard input and output.

  Usage:
    lsp [--lib <src_file>]...

  A document is checked as a program that begins with the library files,
  which are relative to the directory the server is started in. An editor
  can name them instead when it starts: initializationOptions.libraries,
  relative to the root of its workspace. See Sequent.Language_server.
*)

module Server = Sequent.Language_server
module Json = Common.Json

(* What has come in and is not yet taken as a message *)
let incoming = Buffer.create 65536

(* Is there more to read without waiting? *)
let ready () : bool =
  Buffer.length incoming > 0
  || (match Unix.select [Unix.stdin] [] [] 0.0 with
       ([], _, _) -> false | _ -> true)

(* Read more: false at the end of the input *)
let fill () : bool =
  let chunk = Bytes.create 65536 in
  match Unix.read Unix.stdin chunk 0 (Bytes.length chunk) with
    0 -> false
  | n -> Buffer.add_subbytes incoming chunk 0 n; true

(* Where part begins in what has come in *)
let find (part: string) : int option =
  let text = Buffer.contents incoming in
  let n = String.length part in
  let rec at i =
    if i + n > String.length text then None
    else if String.sub text i n = part then Some i
    else at (i + 1) in
  at 0

(* The next message: a header that says how long it is, an empty line, and
  that many bytes. None at the end of the input. *)
let rec next_message () : string option =
  match find "\r\n\r\n" with
    None -> if fill () then next_message () else None
  | Some header_end ->
      let header = Buffer.sub incoming 0 header_end in
      let length = List.find_map (fun line ->
        match String.index_opt line ':' with
          Some i when String.lowercase_ascii (String.sub line 0 i)
                      = "content-length" ->
            int_of_string_opt (String.trim
              (String.sub line (i + 1) (String.length line - i - 1)))
        | _ -> None
      ) (String.split_on_char '\n' header) in
      let start = header_end + 4 in
      (match length with
        None ->
          (* Not a header: skip it *)
          let rest = Buffer.sub incoming start (Buffer.length incoming - start) in
          Buffer.clear incoming;
          Buffer.add_string incoming rest;
          next_message ()
      | Some length ->
          let rec body () =
            if Buffer.length incoming >= start + length then begin
              let message = Buffer.sub incoming start length in
              let rest = Buffer.sub incoming (start + length)
                (Buffer.length incoming - start - length) in
              Buffer.clear incoming;
              Buffer.add_string incoming rest;
              Some message
            end
            else if fill () then body () else None in
          body ())

let send (message: Json.t) : unit =
  let body = Json.to_string message in
  Printf.printf "Content-Length: %d\r\n\r\n%s%!" (String.length body) body

let disk (file: string) : (string, string) result =
  try Ok (In_channel.with_open_bin file In_channel.input_all)
  with Sys_error msg -> Error msg

let () =
  let rec libraries = function
      "--lib" :: file :: rest -> file :: libraries rest
    | [] -> []
    | _ ->
        Printf.eprintf "Usage: %s [--lib <src_file>]...\n" Sys.argv.(0);
        exit 2 in
  set_binary_mode_out stdout true;
  let rec serve (state: Server.state) =
    match next_message () with
      None -> exit (if state.shutdown then 0 else 1)
    | Some text ->
        (match Json.of_string text with
          exception Json.Malformed why ->
            Printf.eprintf "A message that is not JSON: %s\n%!" why;
            serve state
        | message ->
            if Server.is_exit message then
              exit (if state.shutdown then 0 else 1);
            let (state, answers) = Server.handle state message in
            List.iter send answers;
            (* While the editor goes on sending, what it sent is out of
              date: check when it pauses *)
            if ready () then serve state
            else begin
              let (state, reports) = Server.check state ~disk in
              List.iter send reports;
              serve state
            end)
  in
  serve (Server.start ~root:(Sys.getcwd ())
    (libraries (List.tl (Array.to_list Sys.argv))))
