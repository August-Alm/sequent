(**
  module: Focused.Reduce
  description: Reduction/inlining pass for focused commands.
  
  This pass eliminates single-use continuations by inlining:
  
  1. NewInt reduction:
     new k = { v => branch }; cont   where cont has exactly one ⟨r | k⟩
     ==>  cont[⟨r | k⟩ := branch[v := r]]
     
  2. New reduction:
     new k = { m1(xs) => b1, ... }; cont   where cont has exactly one invoke k.m2(ys)
     ==>  cont[invoke k.m2(ys) := b2[xs := ys]]
     
  3. Administrative shifts reduction (always inlined):
     - raise.thunk: let v = raise.thunk(x); ... switch v { raise.thunk(p) => body } ...
       ==> ... body[p := x] ...  (for ALL such switches)
     - lower.return: new k = { lower.return(p) => body }; ... k.lower.return(x) ...
       ==> ... body[p := x] ...  (for ALL such invokes)

  4. Joins. Where a continuation is returned to from several places, its
     body is not copied to each of them at once. It becomes a join, and the
     places jump to it:
       new k = { v => branch }; cont   with several ⟨r | k⟩ in cont
       ==>  join l(v) = branch; cont[⟨r | k⟩ := jump l(r)]
     Focus makes joins of its own, for what follows a value of several
     constructors. An object that is only invoked, in the frame that made
     it, needs no closure either: each method is a join, each invoke a
     jump. A join is copied to its jumps after all if that adds
     few commands (copy_limit): always if there is one jump, and where the
     body is a switch on the value that each jump has just built, since
     every copy keeps one clause. What stays a join, Lift makes a
     definition of.
*)

open Common.Identifiers
open Common.Types

open Terms
open Types.FocusedBase
open Types.FocusedTypes

(* ========================================================================= *)
(* The Commands Inside a Command                                             *)
(* ========================================================================= *)

(* The commands directly inside a command *)
let parts (cmd: command) : command list =
  let bodies = List.map (fun (_, _, _, body) -> body) in
  match cmd with
    Let (_, _, _, _, body) | Lit (_, _, body) | Binop (_, _, _, _, body)
  | Unop (_, _, _, body) | Extern (_, _, _, body) | Alloc (_, _, _, body)
  | Fill (_, _, _, body) | Unfold (_, _, _, _, body) | Take (_, _, _, body)
  | Put (_, _, _, body) -> [body]
  | Switch (_, _, branches) -> bodies branches
  | New (_, _, branches, cont) -> bodies branches @ [cont]
  | NewInt (_, _, _, s1, s2) | NewDest (_, _, _, s1, s2)
  | Join (_, _, s1, s2) | If (_, s1, s2) -> [s1; s2]
  | Invoke _ | Jump _ | Axiom _ | AxiomDest _ | Ret _ | End -> []

(* f applied to the commands directly inside a command *)
let inside (f: command -> command) (cmd: command) : command =
  let branch (xtor, ty_vars, tm_vars, body) = (xtor, ty_vars, tm_vars, f body) in
  match cmd with
    Let (v, dec, xtor, args, body) -> Let (v, dec, xtor, args, f body)
  | Switch (v, dec, branches) -> Switch (v, dec, List.map branch branches)
  | New (k, dec, branches, cont) ->
      New (k, dec, List.map branch branches, f cont)
  | Lit (n, v, body) -> Lit (n, v, f body)
  | NewInt (t, k, v, branch, cont) -> NewInt (t, k, v, f branch, f cont)
  | NewDest (k, d, ty, branch, cont) -> NewDest (k, d, ty, f branch, f cont)
  | Join (label, params, body, rest) -> Join (label, params, f body, f rest)
  | Binop (op, x, y, r, body) -> Binop (op, x, y, r, f body)
  | Unop (op, x, r, body) -> Unop (op, x, r, f body)
  | Extern (name, args, r, body) -> Extern (name, args, r, f body)
  | If (test, s1, s2) -> If (test, f s1, f s2)
  | Alloc (v, d, ty, body) -> Alloc (v, d, ty, f body)
  | Fill (d, v, ty, body) -> Fill (d, v, ty, f body)
  | Unfold (vars, d, dec, xtor, body) -> Unfold (vars, d, dec, xtor, f body)
  | Take (p, v, ty, body) -> Take (p, v, ty, f body)
  | Put (p, v, ty, body) -> Put (p, v, ty, f body)
  | Invoke _ | Jump _ | Axiom _ | AxiomDest _ | Ret _ | End -> cmd

let rec size (cmd: command) : int =
  List.fold_left (fun n part -> n + size part) 1 (parts cmd)

let rec count_jumps (label: sym) (cmd: command) : int =
  match cmd with
    Jump (l, _) when Path.equal l label -> 1
  | _ -> List.fold_left (fun n part -> n + count_jumps label part) 0 (parts cmd)

(* The jumps to a join that run in the frame the join is written in: those
  in no method of an object, nor in a join that such a method jumps to *)
let rec direct_jumps (label: sym) (cmd: command) : int =
  let sum = List.fold_left (fun n part -> n + direct_jumps label part) 0 in
  match cmd with
    Jump (l, _) when Path.equal l label -> 1
  | New (_, _, _, cont) -> direct_jumps label cont
  | Join (inner, _, body, rest) ->
      direct_jumps label rest +
      (if runs_in_frame inner rest then direct_jumps label body else 0)
  | _ -> sum (parts cmd)

and runs_in_frame (label: sym) (rest: command) : bool =
  direct_jumps label rest = count_jumps label rest

(* The invokes of k that run in the frame they are written in *)
let rec direct_invokes (k: var) (cmd: command) : int =
  let sum = List.fold_left (fun n part -> n + direct_invokes k part) 0 in
  match cmd with
    Invoke (k', _, _, _) when Ident.equal k k' -> 1
  | New (_, _, _, cont) -> direct_invokes k cont
  | Join (label, _, body, rest) ->
      direct_invokes k rest +
      (if runs_in_frame label rest then direct_invokes k body else 0)
  | _ -> sum (parts cmd)

(* ========================================================================= *)
(* Administrative Shifts Detection                                           *)
(* ========================================================================= *)

(** Check if a path is the raise.thunk constructor *)
let is_raise_thunk (p: Path.t) : bool = Path.equal p Prim.thunk_sym

(** Check if a path is the lower.return destructor *)
let is_lower_return (p: Path.t) : bool = Path.equal p Prim.return_sym

(* ========================================================================= *)
(* Variable Substitution                                                     *)
(* ========================================================================= *)

(** Substitute a single variable: cmd[old := new] *)
let subst_var (old_v: var) (new_v: var) (cmd: command) : command =
  let sv v = if Ident.equal v old_v then new_v else v in
  let svs vs = List.map sv vs in
  let rec go cmd =
    match cmd with
      Let (v, dec, xtor, args, body) ->
        Let (v, dec, xtor, svs args, if Ident.equal v old_v then body else go body)
    | Switch (v, dec, branches) ->
        Switch (sv v, dec, List.map go_branch branches)
    | New (k, dec, branches, cont) ->
        New (k, dec, List.map go_branch branches,
             if Ident.equal k old_v then cont else go cont)
    | Invoke (v, dec, xtor, args) ->
        Invoke (sv v, dec, xtor, svs args)
    | Jump (label, args) ->
        Jump (label, svs args)
    | Join (label, params, body, rest) ->
        let shadowed = List.exists (fun (p, _) -> Ident.equal p old_v) params in
        Join (label, params, (if shadowed then body else go body), go rest)
    | Axiom (ty, v, k) ->
        Axiom (ty, sv v, sv k)
    | AxiomDest (ty, v, k) ->
        AxiomDest (ty, sv v, sv k)
    | Lit (n, v, body) ->
        Lit (n, v, if Ident.equal v old_v then body else go body)
    | NewInt (t, k, v, branch, cont) ->
        let branch' = if Ident.equal v old_v then branch else go branch in
        let cont' = if Ident.equal k old_v then cont else go cont in
        NewInt (t, k, v, branch', cont')
    | NewDest (k, d, ty, branch, cont) ->
        let branch' = if Ident.equal d old_v then branch else go branch in
        let cont' = if Ident.equal k old_v then cont else go cont in
        NewDest (k, d, ty, branch', cont')
    | Binop (op, x, y, r, body) ->
        Binop (op, sv x, Common.External.map_operand sv y, r,
          if Ident.equal r old_v then body else go body)
    | Unop (op, x, r, body) ->
        Unop (op, sv x, r, if Ident.equal r old_v then body else go body)
    | Extern (name, args, r, body) ->
        Extern (name, List.map sv args, r,
          if Ident.equal r old_v then body else go body)
    | If (test, then_cmd, else_cmd) ->
        If (Common.External.map_test sv test, go then_cmd, go else_cmd)
    | Alloc (v, d, ty, body) ->
        let shadowed = Ident.equal v old_v || Ident.equal d old_v in
        Alloc (v, d, ty, if shadowed then body else go body)
    | Fill (d, v, ty, body) ->
        Fill (sv d, sv v, ty, go body)
    | Unfold (xi_vars, d, dec, xtor, body) ->
        let shadowed = List.exists (Ident.equal old_v) xi_vars in
        Unfold (xi_vars, sv d, dec, xtor, if shadowed then body else go body)
    | Take (p, v, ty, body) ->
        Take (sv p, v, ty, if Ident.equal v old_v then body else go body)
    | Put (p, v, ty, body) ->
        Put (sv p, sv v, ty, go body)
    | Ret (ty, v) ->
        Ret (ty, sv v)
    | End -> End
  and go_branch (xtor, ty_vars, tm_vars, body) =
    let shadowed = List.exists (Ident.equal old_v) tm_vars in
    (xtor, ty_vars, tm_vars, if shadowed then body else go body)
  in
  go cmd

(** Substitute multiple variables in parallel: cmd[old1 := new1, old2 := new2, ...] *)
let subst_vars (pairs: (var * var) list) (cmd: command) : command =
  List.fold_left (fun acc (old_v, new_v) -> subst_var old_v new_v acc) cmd pairs

(* ========================================================================= *)
(* Usage Counting                                                            *)
(* ========================================================================= *)

(** Count occurrences of variable v in command *)
let rec count_uses (v: var) (cmd: command) : int =
  let cv x = if Ident.equal x v then 1 else 0 in
  let cvs xs = List.fold_left (fun acc x -> acc + cv x) 0 xs in
  match cmd with
    Let (_, _, _, args, body) ->
      cvs args + count_uses v body
  | Switch (x, _, branches) ->
      cv x + List.fold_left (fun acc (_, _, _, b) -> acc + count_uses v b) 0 branches
  | New (_, _, branches, cont) ->
      List.fold_left (fun acc (_, _, _, b) -> acc + count_uses v b) 0 branches
      + count_uses v cont
  | Invoke (x, _, _, args) ->
      cv x + cvs args
  | Jump (_, args) ->
      cvs args
  | Join (_, _, body, rest) ->
      count_uses v body + count_uses v rest
  | Axiom (_, x, k) ->
      cv x + cv k
  | AxiomDest (_, x, k) ->
      cv x + cv k
  | Lit (_, _, body) ->
      count_uses v body
  | NewInt (_, _, _, branch, cont) ->
      count_uses v branch + count_uses v cont
  | NewDest (_, _, _, branch, cont) ->
      count_uses v branch + count_uses v cont
  | Binop (_, x, y, _, body) ->
      cv x + cvs (Common.External.operand_vars y) + count_uses v body
  | Unop (_, x, _, body) ->
      cv x + count_uses v body
  | Extern (_, args, _, body) ->
      cvs args + count_uses v body
  | If (test, then_cmd, else_cmd) ->
      cvs (Common.External.test_vars test)
      + count_uses v then_cmd + count_uses v else_cmd
  | Alloc (_, _, _, body) ->
      count_uses v body
  | Fill (d, x, _, body) ->
      cv d + cv x + count_uses v body
  | Unfold (_, d, _, _, body) ->
      cv d + count_uses v body
  | Take (p, _, _, body) ->
      cv p + count_uses v body
  | Put (p, x, _, body) ->
      cv p + cv x + count_uses v body
  | Ret (_, x) ->
      cv x
  | End -> 0

(* ========================================================================= *)
(* Replace-All for Administrative Boxing                                     *)
(* ========================================================================= *)

(** Replace ALL occurrences of `switch v { xtor(params) => body }` where v matches target.
    Used to always inline raise.thunk regardless of use count.
    For each switch, replaces it with body[params := ctor_args]. *)
let rec replace_all_switches_with_args (v: var) (xtor: sym) (ctor_args: var list) (cmd: command) : command =
  let go = replace_all_switches_with_args v xtor ctor_args in
  match cmd with
    Switch (v', _, branches) when Ident.equal v v' ->
      (* Find the matching branch and inline *)
      (match List.find_opt (fun (x, _, _, _) -> Path.equal x xtor) branches with
        Some (_, _, params, branch_body) -> 
          subst_vars (List.combine params ctor_args) (go branch_body)
      | None -> 
          (* xtor not in branches - keep but recurse into branch bodies *)
          Switch (v', cmd |> (function Switch (_, dec, _) -> dec | _ -> assert false),
                  List.map (fun (x, ty, tm, b) -> (x, ty, tm, go b)) branches))
  | Switch (v', dec, branches) ->
      Switch (v', dec, List.map (fun (x, ty, tm, b) -> (x, ty, tm, go b)) branches)
  | Let (x, dec, xt, args, body) ->
      Let (x, dec, xt, args, go body)
  | New (k, dec, branches, cont) ->
      New (k, dec, List.map (fun (x, ty, tm, b) -> (x, ty, tm, go b)) branches, go cont)
  | Invoke (x, dec, xt, args) ->
      Invoke (x, dec, xt, args)
  | Jump (label, args) ->
      Jump (label, args)
  | Join (label, params, body, rest) ->
      Join (label, params, go body, go rest)
  | Axiom (ty, x, k) ->
      Axiom (ty, x, k)
  | AxiomDest (ty, x, k) ->
      AxiomDest (ty, x, k)
  | Lit (n, x, body) ->
      Lit (n, x, go body)
  | NewInt (t, k, x, branch, cont) ->
      NewInt (t, k, x, go branch, go cont)
  | NewDest (k, d, ty, branch, cont) ->
      NewDest (k, d, ty, go branch, go cont)
  | Binop (op, x, y, r, body) ->
      Binop (op, x, y, r, go body)
  | Unop (op, x, r, body) ->
      Unop (op, x, r, go body)
  | Extern (name, args, r, body) ->
      Extern (name, args, r, go body)
  | If (x, then_cmd, else_cmd) ->
      If (x, go then_cmd, go else_cmd)
  | Alloc (v, d, ty, body) ->
      Alloc (v, d, ty, go body)
  | Fill (d, v, ty, body) ->
      Fill (d, v, ty, go body)
  | Unfold (xi_vars, d, dec, xtor_name, body) ->
      Unfold (xi_vars, d, dec, xtor_name, go body)
  | Take (p, v, ty, body) ->
      Take (p, v, ty, go body)
  | Put (p, v, ty, body) ->
      Put (p, v, ty, go body)
  | Ret (ty, x) ->
      Ret (ty, x)
  | End -> End

(** Replace ALL occurrences of `k.xtor(args)` where k matches target.
    Used to always inline lower.return regardless of use count.
    replacement_fn takes the args from the invoke and returns the inlined body. *)
let rec replace_all_invokes (k: var) (xtor: sym) (replacement_fn: var list -> command) (cmd: command) : command =
  let go = replace_all_invokes k xtor replacement_fn in
  match cmd with
    Invoke (k', _, xtor', args) when Ident.equal k k' && Path.equal xtor xtor' ->
      replacement_fn args
  | Invoke (x, dec, xt, args) ->
      Invoke (x, dec, xt, args)
  | Let (x, dec, xt, args, body) ->
      Let (x, dec, xt, args, go body)
  | Switch (v, dec, branches) ->
      Switch (v, dec, List.map (fun (x, ty, tm, b) -> (x, ty, tm, go b)) branches)
  | New (k', dec, branches, cont) ->
      New (k', dec, List.map (fun (x, ty, tm, b) -> (x, ty, tm, go b)) branches, go cont)
  | Jump (label, args) ->
      Jump (label, args)
  | Join (label, params, body, rest) ->
      Join (label, params, go body, go rest)
  | Axiom (ty, x, k') ->
      Axiom (ty, x, k')
  | AxiomDest (ty, x, k') ->
      AxiomDest (ty, x, k')
  | Lit (n, x, body) ->
      Lit (n, x, go body)
  | NewInt (t, k', x, branch, cont) ->
      NewInt (t, k', x, go branch, go cont)
  | NewDest (k', d, ty, branch, cont) ->
      NewDest (k', d, ty, go branch, go cont)
  | Binop (op, x, y, r, body) ->
      Binop (op, x, y, r, go body)
  | Unop (op, x, r, body) ->
      Unop (op, x, r, go body)
  | Extern (name, args, r, body) ->
      Extern (name, args, r, go body)
  | If (x, then_cmd, else_cmd) ->
      If (x, go then_cmd, go else_cmd)
  | Alloc (v, d, ty, body) ->
      Alloc (v, d, ty, go body)
  | Fill (d, v, ty, body) ->
      Fill (d, v, ty, go body)
  | Unfold (xi_vars, d, dec, xtor_name, body) ->
      Unfold (xi_vars, d, dec, xtor_name, go body)
  | Take (p, v, ty, body) ->
      Take (p, v, ty, go body)
  | Put (p, v, ty, body) ->
      Put (p, v, ty, go body)
  | Ret (ty, x) ->
      Ret (ty, x)
  | End -> End

(* ========================================================================= *)
(* Single-Use Detection and Replacement                                      *)
(* ========================================================================= *)

(** Result of trying to find and inline a single use of k *)
type 'a inline_result =
    NotFound           (* k not used *)
  | MultipleUses       (* k used more than once *)
  | Found of 'a        (* k used exactly once, here's the replacement *)

(** Try to find a single Axiom(ty, r, k) and replace it with replacement_fn(r).
    Returns the transformed command if successful. *)
let rec find_and_replace_axiom (k: var) (replacement_fn: var -> command) (cmd: command)
    : command inline_result =
  match cmd with
    Axiom (_, r, k') when Ident.equal k k' ->
      Found (replacement_fn r)
  | Axiom (_, _, _) -> NotFound
  | AxiomDest (_, r, k') when Ident.equal k k' ->
      Found (replacement_fn r)
  | AxiomDest (_, _, _) -> NotFound
  | Let (v, dec, xtor, args, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Let (v, dec, xtor, args, body'))
      | other -> other)
  | Switch (v, dec, branches) ->
      find_and_replace_in_branches k replacement_fn branches
        (fun bs -> Switch (v, dec, bs))
  | New (k', dec, branches, cont) ->
      (* Don't look in branches - k is the consumer being invoked, not created here *)
      (match find_and_replace_axiom k replacement_fn cont with
        Found cont' -> Found (New (k', dec, branches, cont'))
      | other -> other)
  | Invoke (_, _, _, _) -> NotFound
  | Jump (_, _) -> NotFound
  (* The body of a join runs where it is jumped to. From a method of an
    object that is no place to look in, as for New. *)
  | Join (label, params, body, rest) ->
      let in_rest () = find_and_replace_axiom k replacement_fn rest in
      if count_uses k body = 0 || not (runs_in_frame label rest) then
        (match in_rest () with
          Found rest' -> Found (Join (label, params, body, rest'))
        | other -> other)
      else
        (match find_and_replace_axiom k replacement_fn body, in_rest () with
          Found body', Found rest' -> Found (Join (label, params, body', rest'))
        | Found body', NotFound -> Found (Join (label, params, body', rest))
        | NotFound, Found rest' -> Found (Join (label, params, body, rest'))
        | NotFound, NotFound -> NotFound
        | _ -> MultipleUses)
  | Lit (n, v, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Lit (n, v, body'))
      | other -> other)
  | NewInt (t, k', v, branch, cont) ->
      (* k might be used in branch (if k is captured) or in cont *)
      let in_branch = count_uses k branch in
      let in_cont = count_uses k cont in
      if in_branch > 0 && in_cont > 0 then MultipleUses
      else if in_branch > 0 then
        (match find_and_replace_axiom k replacement_fn branch with
          Found branch' -> Found (NewInt (t, k', v, branch', cont))
        | other -> other)
      else
        (match find_and_replace_axiom k replacement_fn cont with
          Found cont' -> Found (NewInt (t, k', v, branch, cont'))
        | other -> other)
  | NewDest (k', d, ty, branch, cont) ->
      (* k might be used in branch (if k is captured) or in cont *)
      let in_branch = count_uses k branch in
      let in_cont = count_uses k cont in
      if in_branch > 0 && in_cont > 0 then MultipleUses
      else if in_branch > 0 then
        (match find_and_replace_axiom k replacement_fn branch with
          Found branch' -> Found (NewDest (k', d, ty, branch', cont))
        | other -> other)
      else
        (match find_and_replace_axiom k replacement_fn cont with
          Found cont' -> Found (NewDest (k', d, ty, branch, cont'))
        | other -> other)
  | Binop (op, x, y, r, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Binop (op, x, y, r, body'))
      | other -> other)
  | Unop (op, x, r, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Unop (op, x, r, body'))
      | other -> other)
  | Extern (name, args, r, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Extern (name, args, r, body'))
      | other -> other)
  | If (v, then_cmd, else_cmd) ->
      (* k might be in both branches - that's OK if at most one use per branch *)
      let in_then = count_uses k then_cmd in
      let in_else = count_uses k else_cmd in
      (* Multiple uses within a single branch is not OK *)
      if in_then > 1 || in_else > 1 then MultipleUses
      (* No uses at all *)
      else if in_then = 0 && in_else = 0 then NotFound
      (* Uses in both branches (at most one each) - try to inline in both *)
      else if in_then > 0 && in_else > 0 then
        (match find_and_replace_axiom k replacement_fn then_cmd,
               find_and_replace_axiom k replacement_fn else_cmd with
          Found then', Found else' -> Found (If (v, then', else'))
        | Found then', NotFound -> Found (If (v, then', else_cmd))
        | NotFound, Found else' -> Found (If (v, then_cmd, else'))
        | NotFound, NotFound -> NotFound
        | _ -> MultipleUses)
      (* Use in only one branch *)
      else if in_then > 0 then
        (match find_and_replace_axiom k replacement_fn then_cmd with
          Found then' -> Found (If (v, then', else_cmd))
        | other -> other)
      else
        (match find_and_replace_axiom k replacement_fn else_cmd with
          Found else' -> Found (If (v, then_cmd, else'))
        | other -> other)
  | Alloc (v, d, ty, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Alloc (v, d, ty, body'))
      | other -> other)
  | Fill (d, v, ty, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Fill (d, v, ty, body'))
      | other -> other)
  | Unfold (xi_vars, d, dec, xtor, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Unfold (xi_vars, d, dec, xtor, body'))
      | other -> other)
  | Take (p, v, ty, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Take (p, v, ty, body'))
      | other -> other)
  | Put (p, v, ty, body) ->
      (match find_and_replace_axiom k replacement_fn body with
        Found body' -> Found (Put (p, v, ty, body'))
      | other -> other)
  | Ret (_, _) -> NotFound
  | End -> NotFound

and find_and_replace_in_branches (k: var) (replacement_fn: var -> command)
    (branches: branch list) (rebuild: branch list -> command) : command inline_result =
  (* Check which branches contain k - at most one use per branch is OK *)
  let with_counts = List.map (fun ((_, _, _, body) as br) ->
    (br, count_uses k body)
  ) branches in
  (* Check if any branch has more than one use *)
  let has_multi = List.exists (fun (_, c) -> c > 1) with_counts in
  let has_any = List.exists (fun (_, c) -> c > 0) with_counts in
  if has_multi then MultipleUses
  else if not has_any then NotFound
  else
    (* At most one use per branch - try to inline in all branches that have k *)
    let any_replaced = ref false in
    let replaced_branches = List.map (fun ((xtor, ty_vars, tm_vars, body), cnt) ->
      if cnt = 0 then (xtor, ty_vars, tm_vars, body)
      else
        match find_and_replace_axiom k replacement_fn body with
          Found body' -> any_replaced := true; (xtor, ty_vars, tm_vars, body')
        | _ -> (xtor, ty_vars, tm_vars, body)
    ) with_counts in
    if !any_replaced then Found (rebuild replaced_branches)
    else NotFound

(** Try to find a single Invoke(k, _, xtor, args) and replace it.
    Returns (xtor, args, transformed_cont) if successful. *)
let rec find_and_replace_invoke (k: var) (cmd: command)
    : (sym * var list * (command -> command)) inline_result =
  match cmd with
    Invoke (k', _, xtor, args) when Ident.equal k k' ->
      Found (xtor, args, fun replacement -> replacement)
  | Invoke (_, _, _, _) -> NotFound
  | Let (v, dec, xtor, args, body) ->
      (match find_and_replace_invoke k body with
        Found (x, a, rebuild) ->
          Found (x, a, fun r -> Let (v, dec, xtor, args, rebuild r))
      | other -> other)
  | Switch (v, dec, branches) ->
      find_invoke_in_branches k branches
        (fun bs -> Switch (v, dec, bs))
  | New (k', dec, branches, cont) ->
      (match find_and_replace_invoke k cont with
        Found (x, a, rebuild) ->
          Found (x, a, fun r -> New (k', dec, branches, rebuild r))
      | other -> other)
  | Axiom (_, _, _) -> NotFound
  | AxiomDest (_, _, _) -> NotFound
  | Jump (_, _) -> NotFound
  | Join (label, params, body, rest) ->
      let in_body = count_uses k body in
      let in_rest = count_uses k rest in
      if in_body > 0 && in_rest > 0 then MultipleUses
      else if in_body = 0 then
        (match find_and_replace_invoke k rest with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> Join (label, params, body, rebuild r))
        | other -> other)
      else if runs_in_frame label rest then
        (match find_and_replace_invoke k body with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> Join (label, params, rebuild r, rest))
        | other -> other)
      else NotFound
  | Lit (n, v, body) ->
      (match find_and_replace_invoke k body with
       | Found (x, a, rebuild) ->
           Found (x, a, fun r -> Lit (n, v, rebuild r))
       | other -> other)
  | NewInt (t, k', v, branch, cont) ->
      let in_branch = count_uses k branch in
      let in_cont = count_uses k cont in
      if in_branch > 0 && in_cont > 0 then MultipleUses
      else if in_branch > 0 then
        (match find_and_replace_invoke k branch with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> NewInt (t, k', v, rebuild r, cont))
        | other -> other)
      else
        (match find_and_replace_invoke k cont with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> NewInt (t, k', v, branch, rebuild r))
        | other -> other)
  | NewDest (k', d, ty, branch, cont) ->
      let in_branch = count_uses k branch in
      let in_cont = count_uses k cont in
      if in_branch > 0 && in_cont > 0 then MultipleUses
      else if in_branch > 0 then
        (match find_and_replace_invoke k branch with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> NewDest (k', d, ty, rebuild r, cont))
        | other -> other)
      else
        (match find_and_replace_invoke k cont with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> NewDest (k', d, ty, branch, rebuild r))
        | other -> other)
  | Binop (op, x, y, r, body) ->
      (match find_and_replace_invoke k body with
        Found (xtor, a, rebuild) ->
          Found (xtor, a, fun rep -> Binop (op, x, y, r, rebuild rep))
      | other -> other)
  | Unop (op, x, r, body) ->
      (match find_and_replace_invoke k body with
        Found (xtor, a, rebuild) ->
          Found (xtor, a, fun rep -> Unop (op, x, r, rebuild rep))
      | other -> other)
  | Extern (name, args, r, body) ->
      (match find_and_replace_invoke k body with
        Found (xtor, a, rebuild) ->
          Found (xtor, a, fun rep -> Extern (name, args, r, rebuild rep))
      | other -> other)
  | If (v, then_cmd, else_cmd) ->
      let in_then = count_uses k then_cmd in
      let in_else = count_uses k else_cmd in
      if in_then > 0 && in_else > 0 then MultipleUses
      else if in_then > 0 then
        (match find_and_replace_invoke k then_cmd with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> If (v, rebuild r, else_cmd))
        | other -> other)
      else
        (match find_and_replace_invoke k else_cmd with
          Found (x, a, rebuild) ->
            Found (x, a, fun r -> If (v, then_cmd, rebuild r))
        | other -> other)
  | Alloc (v, d, ty, body) ->
      (match find_and_replace_invoke k body with
        Found (xtor, a, rebuild) ->
          Found (xtor, a, fun rep -> Alloc (v, d, ty, rebuild rep))
      | other -> other)
  | Fill (d, v, ty, body) ->
      (match find_and_replace_invoke k body with
        Found (xtor, a, rebuild) ->
          Found (xtor, a, fun rep -> Fill (d, v, ty, rebuild rep))
      | other -> other)
  | Unfold (xi_vars, d, dec, xtor_name, body) ->
      (match find_and_replace_invoke k body with
        Found (x, a, rebuild) ->
          Found (x, a, fun rep -> Unfold (xi_vars, d, dec, xtor_name, rebuild rep))
      | other -> other)
  | Take (p, v, ty, body) ->
      (match find_and_replace_invoke k body with
        Found (x, a, rebuild) ->
          Found (x, a, fun rep -> Take (p, v, ty, rebuild rep))
      | other -> other)
  | Put (p, v, ty, body) ->
      (match find_and_replace_invoke k body with
        Found (x, a, rebuild) ->
          Found (x, a, fun rep -> Put (p, v, ty, rebuild rep))
      | other -> other)
  | Ret (_, _) -> NotFound
  | End -> NotFound

and find_invoke_in_branches (k: var) (branches: branch list)
    (rebuild_switch: branch list -> command)
    : (sym * var list * (command -> command)) inline_result =
  let with_counts = List.map (fun ((_, _, _, body) as br) ->
    (br, count_uses k body)
  ) branches in
  let total = List.fold_left (fun acc (_, c) -> acc + c) 0 with_counts in
  if total = 0 then NotFound
  else if total > 1 then MultipleUses
  else
    let rec process prefix = function
        [] -> NotFound
      | ((xtor, ty_vars, tm_vars, body), cnt) :: rest ->
          if cnt = 0 then
            process (prefix @ [(xtor, ty_vars, tm_vars, body)]) rest
          else
            match find_and_replace_invoke k body with
              Found (x, a, rebuild_body) ->
                let rest_branches = List.map fst rest in
                Found (x, a, fun r ->
                  rebuild_switch (prefix @ [(xtor, ty_vars, tm_vars, rebuild_body r)] @ rest_branches))
            | other -> other
    in
    process [] with_counts

(* ========================================================================= *)
(* Main Reduction Pass                                                       *)
(* ========================================================================= *)

(* let v = xtor(args); body, where body is reduced *)
let reduce_let (v: var) (dec: dec) (xtor: sym) (args: var list)
    (body: command) : command =
  (* Special case: raise.thunk is administrative boxing - always inline ALL switches *)
  if is_raise_thunk xtor then
    (* Replace all `switch v { raise.thunk(params) => branch }` with branch[params := args] *)
    let result = replace_all_switches_with_args v xtor args body in
    (* If v is still used (in non-switch contexts), keep the Let *)
    if count_uses v result > 0 then Let (v, dec, xtor, args, result)
    else result
  else
    (* Normal case: case-of-known-constructor *)
    (match body with
      Switch (v', dec', branches) when Ident.equal v v' && Path.equal dec.name dec'.name ->
        (* v is used as switch scrutinee - find matching branch *)
        (match List.find_opt (fun (x, _, _, _) -> Path.equal x xtor) branches with
          Some (_, _ty_vars, tm_vars, branch_body) ->
            (* Only inline if v is not used in branch_body *)
            if count_uses v branch_body = 0 then
              let pairs = List.combine tm_vars args in
              subst_vars pairs branch_body
            else
              Let (v, dec, xtor, args, body)
        | None ->
            (* xtor not found - keep original *)
            Let (v, dec, xtor, args, body))
    | _ -> Let (v, dec, xtor, args, body))

(* The commands that copies of a join may add to a definition. With more,
  the join stays and is jumped to: a taken branch more on that way. *)
let copy_limit = 32

let joins = ref 0

(* A label for a join. The number is only there for the reader. *)
let fresh_label () : sym =
  incr joins;
  Path.of_ident (Ident.mk ("join" ^ string_of_int !joins))

(* The body of a join in place of the jumps to it. A jump with the value
  it has just built is a let again, with its reductions. *)
let rec inline_join (label: sym) (params: (var * chiral_typ) list)
    (body: command) (cmd: command) : command =
  let enter args = subst_vars (List.combine (List.map fst params) args) body in
  match cmd with
    Let (v, dec, xtor, args, Jump (l, [v']))
      when Path.equal l label && Ident.equal v v' ->
      reduce_let v dec xtor args (enter [v])
  | Jump (l, args) when Path.equal l label -> enter args
  | _ -> inside (inline_join label params body) cmd

(* join label(params) = body; rest, where body and rest are reduced *)
let reduce_join (label: sym) (params: (var * chiral_typ) list)
    (body: command) (rest: command) : command =
  let jumps = count_jumps label rest in
  let shared = Join (label, params, body, rest) in
  if jumps = 0 then rest
  else if (jumps - 1) * size body <= copy_limit then
    inline_join label params body rest
  else match params, body with
    [(v, _)], Switch (v', _, _) when Ident.equal v v' ->
      let copied = inline_join label params body rest in
      if size copied <= size shared + copy_limit then copied else shared
  | _ -> shared

(* new k = { m(xs) => b, .. }; cont, where cont only invokes k, in the
  frame it is in: no object is needed. Each method is a join, and an
  invoke of it a jump:
    join l(xs) = b; ..; cont[k.m(ys) := jump l(ys)] *)
let methods_as_joins (k: var) (dec: dec) (branches: branch list)
    (cont: command) : command option =
  let typed (xtor, ty_vars, tm_vars, body) =
    match find_xtor dec xtor with
      Some x when ty_vars = []
                  && List.length x.argument_types = List.length tm_vars ->
        Some (xtor, fresh_label (), List.combine tm_vars x.argument_types, body)
    | _ -> None in
  let methods = List.filter_map typed branches in
  let uses = count_uses k cont in
  (* Every use is then an invoke: one that passes k on uses it twice *)
  if List.length methods < List.length branches
     || uses = 0 || direct_invokes k cont < uses then None
  else
    let jumps = List.fold_left (fun cont (xtor, label, _, _) ->
      replace_all_invokes k xtor (fun args -> Jump (label, args)) cont
    ) cont methods in
    Some (List.fold_left (fun rest (_, label, params, body) ->
      reduce_join label params body rest) jumps methods)

(** Reduce a single command, attempting to inline single-use continuations *)
let rec reduce_cmd (cmd: command) : command =
  match cmd with
    NewInt (t, k, v, branch, cont) ->
      let branch' = reduce_cmd branch in
      let cont' = reduce_cmd cont in
      (* Each Axiom(ty, r, k) goes on with branch'[v := r], by a join *)
      let label = fresh_label () in
      (match find_and_replace_axiom k (fun r -> Jump (label, [r])) cont' with
        Found result when count_uses k result = 0 ->
          reduce_join label [(v, Prd (Ext t))] branch' result
      | _ -> NewInt (t, k, v, branch', cont'))

  | NewDest (k, d, ty, branch, cont) ->
      let branch' = reduce_cmd branch in
      let cont' = reduce_cmd cont in
      (* Each AxiomDest(ty, r, k) goes on with branch'[d := r], by a join *)
      let label = fresh_label () in
      (match find_and_replace_axiom k (fun r -> Jump (label, [r])) cont' with
        Found result when count_uses k result = 0 ->
          reduce_join label [(d, Prd (Dest ty))] branch' result
      | _ -> NewDest (k, d, ty, branch', cont'))

  | Join (label, params, body, rest) ->
      reduce_join label params (reduce_cmd body) (reduce_cmd rest)
        
  | New (k, dec, branches, cont) ->
      let branches' = List.map reduce_branch branches in
      let cont' = reduce_cmd cont in
      (* Special case: lower.return is administrative boxing - always inline ALL invokes *)
      (match branches' with
       [(xtor, _, tm_vars, body)] when is_lower_return xtor ->
          (* Each k.lower.return(args) goes on with body[tm_vars := args], by a join *)
          let label = fresh_label () in
          let jumps = replace_all_invokes k xtor
            (fun args -> Jump (label, args)) cont' in
          let types = match find_xtor dec xtor with
              Some x -> x.argument_types | None -> [] in
          if count_uses k jumps = 0
             && List.length types = List.length tm_vars then
            reduce_join label (List.combine tm_vars types) body jumps
          else
            (* k is still used (in non-invoke contexts): the New stays *)
            New (k, dec, branches', replace_all_invokes k xtor
              (fun args -> subst_vars (List.combine tm_vars args) body) cont')
      | _ ->
          (* Normal case: try to inline single-use invoke *)
          (match find_and_replace_invoke k cont' with
            Found (xtor, args, rebuild) ->
              (* Find the matching branch *)
              (match List.find_opt (fun (x, _, _, _) -> Path.equal x xtor) branches' with
                Some (_, _ty_vars, tm_vars, body) ->
                  (* Substitute args for params in the branch body *)
                  let pairs = List.combine tm_vars args in
                  let inlined = rebuild (subst_vars pairs body) in
                  (* k may also be passed on as a value; then it has to stay *)
                  if count_uses k inlined = 0 then inlined
                  else New (k, dec, branches', cont')
              | None ->
                  (* xtor not found - shouldn't happen, keep original *)
                  New (k, dec, branches', cont'))
          | _ ->
              (match methods_as_joins k dec branches' cont' with
                Some joined -> joined
              | None -> New (k, dec, branches', cont'))))

  (* Recursively reduce in all other constructs *)
  | Let (v, dec, xtor, args, body) ->
      reduce_let v dec xtor args (reduce_cmd body)
  | Switch (v, dec, branches) ->
      Switch (v, dec, List.map reduce_branch branches)
  | Invoke (v, dec, xtor, args) ->
      Invoke (v, dec, xtor, args)
  | Jump (label, args) ->
      Jump (label, args)
  | Axiom (ty, v, k) ->
      Axiom (ty, v, k)
  | AxiomDest (ty, v, k) ->
      AxiomDest (ty, v, k)
  | Lit (n, v, body) ->
      Lit (n, v, reduce_cmd body)
  | Binop (op, x, y, r, body) ->
      Binop (op, x, y, r, reduce_cmd body)
  | Unop (op, x, r, body) ->
      Unop (op, x, r, reduce_cmd body)
  | Extern (name, args, r, body) ->
      Extern (name, args, r, reduce_cmd body)
  | If (v, then_cmd, else_cmd) ->
      If (v, reduce_cmd then_cmd, reduce_cmd else_cmd)
  | Alloc (v, d, ty, body) ->
      Alloc (v, d, ty, reduce_cmd body)
  | Fill (d, v, ty, body) ->
      Fill (d, v, ty, reduce_cmd body)
  | Unfold (xi_vars, d, dec, xtor, body) ->
      Unfold (xi_vars, d, dec, xtor, reduce_cmd body)
  | Take (p, v, ty, body) ->
      Take (p, v, ty, reduce_cmd body)
  | Put (p, v, ty, body) ->
      Put (p, v, ty, reduce_cmd body)
  | Ret (ty, v) ->
      Ret (ty, v)
  | End -> End

and reduce_branch ((xtor, ty_vars, tm_vars, body): branch) : branch =
  (xtor, ty_vars, tm_vars, reduce_cmd body)

(** Reduce a definition *)
let reduce_def (def: definition) : definition =
  { def with body = reduce_cmd def.body }
