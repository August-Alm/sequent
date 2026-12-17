(*
  The binary trees problem from the language benchmark game.
  With input 21 it runs in 3.29s with the current (17/12 2026)
  compiler, on an M2 Mac pro.
*)
open Stdlib
open Tuple

data tree: type where
  { empty: tree
  ; node:  int -> tree -> tree -> tree
  }

--- acc times x to the power n, for 0 <= n
let pow_loop(x: int)(n: int)(acc: int): int =
  if(n == 0) then acc
  else
    let acc = if(n % 2 == 0) then acc else acc * x in
    pow_loop(x * x)(n / 2)(acc)

let pow(x: int)(n: int): int = pow_loop(x)(n)(1)

let report(s: string)(d: int)(c: int): unit =
  let _ = Io.print(s) in
  let _ = Io.print(" of depth ") in
  let _ = Io.print(Int.to_str(d)) in
  let _ = Io.print("\t check:") in
  let _ = Io.print(Int.to_str(c)) in
  Io.print("\n")

let min_depth: int = 4

let get_max_depth(): int =
  let s = Io.argv_str(1) in
  let no = Int.parse(&s) in
  let n = Option.get_or(10)(no) in
  let d = min_depth + 2 in
  let _ = Str.free(s) in
  if(d < n) then n else d

let check_from(t: tree)(acc: int): int =
  match t with
  { empty => acc
  ; node(i)(l)(r) => check_from(r)(check_from(l)(acc + 1))
  }

let check(t: tree): int = check_from(t)(0)

--- The tree is built from the root down, into a destination
let make_into(i: int)(d: int)(dst: dest(tree)): unit =
  if(d == 0) then fill(dst)(node(i)(empty)(empty))
  else
    let d2 = d - 1 in
    let (di, dl, dr) = dst @ node in
    let _ = fill(di)(i) in
    let _ = make_into(d)(d2)(dl) in
    make_into(d2)(d2)(dr)

let make(i: int)(d: int): tree =
  let r =
    update alloc{tree}() with
    { (dst) => make_into(i)(d)(dst)
    }
  in finalize(r)
  
let sum_trees(d: int)(i: int)(c: int): int =
  if(i == 0) then c
  else sum_trees(d)(i - 1)(c + check(make(0)(d)))

let depth(d: int)(m: int): unit =
  if(d < m + 1) then
    let n = pow(2)(m - d + min_depth) in
    let _ = report("trees")(d)(sum_trees(d)(n)(0)) in
    depth(d + 2)(m)
  else
    ()
  
let main(): int =
  let max_depth = get_max_depth() in
  let stretch_depth = max_depth + 1 in
  --- stretch memory tree
  let c = check(make(0)(stretch_depth)) in
  let _ = report("stretch tree")(stretch_depth)(c) in
  --- allocate a long lived tree
  let long = make(0)(max_depth) in
  --- allocate, walk and deallocate many bottom-up binary trees
  let _ = depth(min_depth)(max_depth) in
  --- confirm the long-lived binary tree still exists
  let _ = report("long-lived tree")(max_depth)(check(long)) in
  1
