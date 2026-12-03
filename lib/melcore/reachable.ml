(**
  module: Melcore.Reachable
  description: The definitions that a program runs.
*)

open Common.Identifiers
open Terms

(* The names that the terms of a definition mention. Types are left out: a
  definition that only types call is evaluated by the checkers, not run. *)
let mentions (def: typed_term_def) : Path.t list =
  let found = ref [] in
  let path p = found := p :: !found; p in
  (* The map is run for what it visits *)
  ignore (map_typed_def Fun.id path Fun.id def);
  !found

(* The definitions that the roots reach, in the order of the table *)
let keep (roots: Path.t list) (defs: typed_definitions) : typed_definitions =
  let rec visit reached p =
    if List.exists (Path.equal p) reached then reached
    else
      match Path.find_opt p defs with
        Some def -> List.fold_left visit (p :: reached) (mentions def)
      | None -> reached
  in
  let reached = List.fold_left visit [] roots in
  Path.filter (fun p _ -> List.exists (Path.equal p) reached) defs
