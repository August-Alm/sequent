(**
  module: Focused.Branch
  description: Literals and comparisons go to where they are read.

  A literal that one operator reads as its second operand is that operand.
  For an operator that commutes, it may be the first one:

    let y = n; let v = x + y; s               ==>  let v = x + n; s
    let x = n; let v = x * y; s               ==>  let v = y * n; s

  A comparison leaves 1 or 0 in a variable, and an if tests that variable.
  Where the if is the only reader, it tests the comparison instead:

    let v = x == y; if v { s1 } else { s2 }   ==>  if x == y { s1 } else { s2 }
    let v = not(x); if v { s1 } else { s2 }   ==>  if x { s2 } else { s1 }
    let y = n; if x == y { s1 } else { s2 }   ==>  if x == n { s1 } else { s2 }

  A test that reads nothing but a literal is decided here:

    let x = 3; if x < 5 { s1 } else { s2 }    ==>  let x = 3; s1

  A constructed value that nothing reads is not made. Inlining leaves such
  values behind, like the unit of a fill:

    let v = xtor(args); s                     ==>  s
*)

open Common.Identifiers
open Common.External
open Terms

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

let unused (v: var) (cmds: command list) : bool =
  List.for_all (fun cmd -> Reduce.count_uses v cmd = 0) cmds

let commutes : binop -> bool = function
    Add | Mul | Eq | And | Or | FAdd | FMul | FEq -> true
  | Sub | Div | Rem | Lt | Poke | Poke8 | Slot | FSub | FDiv | FLt -> false

(* From the inside out, so that the if of one rule is the result of another *)
let rec fuse (cmd: command) : command =
  match inside fuse cmd with
    Lit (n, v, Binop (op, x, Variable y, r, body))
      when Ident.equal v y && not (Ident.equal v x) && unused v [body] ->
      Binop (op, x, Literal n, r, body)
  | Lit (n, v, Binop (op, x, Variable y, r, body))
      when commutes op && Ident.equal v x && not (Ident.equal v y)
           && unused v [body] ->
      Binop (op, y, Literal n, r, body)
  | Binop ((Eq | Lt | FEq | FLt) as op, x, y, v, If (Nonzero w, s1, s2))
      when Ident.equal v w && unused v [s1; s2] ->
      let relation = match op with
          Eq -> Equal | Lt -> Less | FEq -> FloatEqual | _ -> FloatLess in
      If (Compare (relation, x, y), s1, s2)
  | Unop (Not, x, v, If (Nonzero w, s1, s2))
      when Ident.equal v w && unused v [s1; s2] ->
      If (Nonzero x, s2, s1)
  | Lit (n, v, If (Compare (relation, x, Variable y), s1, s2))
      when Ident.equal v y && not (Ident.equal v x) && unused v [s1; s2] ->
      If (Compare (relation, x, Literal n), s1, s2)
  | Lit (n, v, If (Compare (Equal, x, Variable y), s1, s2))
      when Ident.equal v x && not (Ident.equal v y) && unused v [s1; s2] ->
      If (Compare (Equal, y, Literal n), s1, s2)
  | Lit (n, v, If ((Nonzero x | Compare (_, x, Literal _)) as test, s1, s2))
      when Ident.equal v x ->
      let taken = if eval_test (fun _ -> n) test then s1 else s2 in
      if unused v [taken] then taken else Lit (n, v, taken)
  | Let (v, _, _, _, body) when unused v [body] -> body
  | cmd -> cmd

let fuse_def (def: definition) : definition =
  { def with body = fuse def.body }
