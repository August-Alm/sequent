(**
  module: Aarch64.Substitution
  description: Substitution encoding helpers.
*)

open Code

module Tree = struct

  type t = Back | Node of Register.t * (t list)

  type root = Start of Register.t * (t list)

  let rec nodes = function
      Back -> [] | Node (x, ts) -> x :: List.concat_map nodes ts

  let rec refers_back = function
      Back -> true | Node (_, ts) -> List.exists refers_back ts

  let visited_by (Start (x, ts)) =
    if List.exists refers_back ts
    then x :: List.concat_map nodes ts
    else List.concat_map nodes ts
  
  (* What was visited is a target of no register after it. The graph is
    as long as the places in use: it is changed where it is. *)
  let delete_targets visited graph =
    Array.iteri (fun n targets ->
      if targets <> [] then
        graph.(n) <- List.filter (fun y ->
          List.for_all (fun x -> not (Register.equal x y)) visited) targets
    ) graph

  let delete_all x ys = List.filter (fun y -> not (Register.equal x y)) ys

  let get_nth graph nd = graph.(Register.to_int nd)

  let rec spanning_tree graph r nd =
    if r = nd then Back
    else Node (nd, List.map (spanning_tree graph r) (get_nth graph nd))

  (* A tree from each register in turn *)
  let spanning_forest graph =
    let roots = ref [] in
    Array.iteri (fun n _ ->
      let x = Register.mk n in
      let ts = List.map (spanning_tree graph x) (delete_all x (get_nth graph x)) in
      let r = Start (x, ts) in
      (match visited_by r with
        [] -> ()
      | visited -> delete_targets visited graph);
      roots := r :: !roots) graph;
    List.rev !roots
  
  (* move makes the instruction that copies its second register to its
    first; temp is a register that holds nothing *)
  let rec tree_moves move temp x = function
      Back -> move temp x :: []
    | Node (y, ts) -> move y x :: List.concat_map (tree_moves move temp y) ts

  let root_moves move temp (Start (x, xs)) =
    if List.exists refers_back xs
    then List.rev (move x temp :: List.concat_map (tree_moves move temp x) xs)
    else List.rev (List.concat_map (tree_moves move temp x) xs)
end

(* The graph has the targets of each register and each word for values, by
  its number *)
let exchange move temp (graph: Register.t list list) : code =
  List.concat_map (Tree.root_moves move temp)
    (Tree.spanning_forest (Array.of_list graph))

let code_exhange (graph: Register.t list list) : code =
  exchange (fun rd rs -> MOVR (rd, rs)) Register.temp graph

(* The same for the float registers *)
let code_float_exchange (graph: Register.t list list) : code =
  exchange (fun rd rs -> FMOVR (rd, rs)) Register.float_temp graph