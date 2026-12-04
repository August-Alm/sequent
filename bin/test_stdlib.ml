(**
  Tests of the standard library in mc/. Every program has mc/stdlib.mc in
  front of it. The library is read from disk, so run the suite from the
  repository root.
*)

open Test_runner

let libs = ["mc/stdlib.mc"]

let () =
  print_endline "\n╔══════════════════════════════════════════════════════════════╗";
  print_endline "║              STANDARD LIBRARY TEST SUITE                     ║";
  print_endline "╚══════════════════════════════════════════════════════════════╝\n";

  (* Test 1: Nat, after opening the library and the module *)
  run_test ~libs
    ~name: "Nat: arithmetic"
    ~expected: 42
    {|
open Stdlib
open Nat

let three: nat = succ(succ(succ(zero)))

let main: int = to_int(add(pred(add(mul(three)(three))(three)))(of_int(31)))
    |};

  (* Test 2: Option, opened by its path *)
  run_test ~libs
    ~name: "Option: map, bind and defaults"
    ~expected: 42
    {|
open Stdlib.Option

let half(n: int): option(int) = if(n == 0) then none{int} else some{int}(n / 2)

let main: int =
  get_or{int}(0)(map{int}{int}(fun x => x + 1)(some{int}(20)))
  + get_or{int}(0)(bind{int}{int}(some{int}(40))(half))
  + is_some{int}(some{int}(7))
  + is_some{int}(bind{int}{int}(some{int}(0))(half))
    |};

  (* Test 3: Tuple, by qualified names only *)
  run_test ~libs
    ~name: "Tuple: projections and swap"
    ~expected: 42
    {|
let t: Stdlib.Tuple.tuple(int)(int) = Stdlib.Tuple.mk_tuple{int}{int}(50)(8)

let main: int =
  Stdlib.Tuple.first{int}{int}(t) - Stdlib.Tuple.second{int}{int}(t)
  + Stdlib.Tuple.first{int}{int}(Stdlib.Tuple.swap{int}{int}(t)) - 8
    |};

  (* Test 4: Pair, through a module alias *)
  run_test ~libs
    ~name: "Pair: observations and swap"
    ~expected: 42
    {|
module P = Stdlib.Pair

let main: int =
  let p = P.make{int}{int}(50)(8) in
  let q = P.swap{int}{int}(p) in
  P.fst{int}{int}(p) - P.snd{int}{int}(p)
  + P.fst{int}{int}(q) - P.snd{int}{int}(q) + 42
    |};

  (* Test 5: One module of the library uses another *)
  run_test ~libs
    ~name: "Pair and Tuple: conversions"
    ~expected: 42
    {|
open Stdlib

let main: int =
  let t = Tuple.mk_tuple{int}{int}(40)(2) in
  let u = Pair.to_tuple{int}{int}(Pair.swap{int}{int}(Pair.of_tuple{int}{int}(t))) in
  Tuple.second{int}{int}(u) - Tuple.first{int}{int}(u) + 4
    |};

  (* Test 6 *)
  run_test ~libs
    ~name: "List: append, reverse, length, sum and head"
    ~expected: 42
    {|
open Stdlib
open List

let xs: list(int) = cons{int}(1)(cons{int}(2)(cons{int}(3)(nil{int})))

let main: int =
  let both = append{int}(xs)(reverse{int}(xs)) in
  length{int}(both) * 5 + sum(both)
  + Option.get_or{int}(0)(head{int}(reverse{int}(xs))) - 3
    |};

  (* Test 7 *)
  run_test ~libs
    ~name: "List: map, fold and zip"
    ~expected: 42
    {|
open Stdlib
open List

let xs: list(int) = cons{int}(1)(cons{int}(2)(cons{int}(3)(nil{int})))

let weigh(t: Tuple.tuple(int)(int)): int =
  Tuple.first{int}{int}(t) * Tuple.second{int}{int}(t)

let main: int =
  sum(map{int}{int}(fun x => x * x)(xs))
  + fold{int}{int}(fun x acc => x + acc)(0)(xs)
  + sum(map{Tuple.tuple(int)(int)}{int}(weigh)(zip{int}{int}(xs)(reverse{int}(xs))))
  + 12
    |};

  (* Test 8 *)
  run_test ~libs
    ~name: "Vec: head, tail and length"
    ~expected: 42
    {|
open Stdlib
open Nat

let two: Vec.vec(int)(succ(succ(zero))) =
  Vec.cons{int}{succ(zero)}(4)(Vec.cons{int}{zero}(6)(Vec.nil{int}))

let main: int =
  Vec.head{int}{succ(zero)}(two) * 8
  + Vec.head{int}{zero}(Vec.tail{int}{succ(zero)}(two))
  + Vec.length{int}{succ(succ(zero))}(two) * 2
    |};

  (* Test 9: The length of an appended vector is computed by Nat.add *)
  run_test ~libs
    ~name: "Vec: append, map and to_list"
    ~expected: 42
    {|
open Stdlib
open Nat

let one: Vec.vec(int)(succ(zero)) = Vec.cons{int}{zero}(7)(Vec.nil{int})

let triple_sum(v: Vec.vec(int)(succ(succ(zero)))): int =
  List.sum(Vec.to_list{int}{succ(succ(zero))}(
    Vec.map{int}{int}{succ(succ(zero))}(fun x => x * 3)(v)))

let main: int = triple_sum(Vec.append{int}{succ(zero)}{succ(zero)}(one)(one))
    |};

  (* Test 10: The type of head asks for a vector that is not empty *)
  run_reject_test ~libs
    ~name: "Reject: head of an empty vector"
    ~expected: "≠ Stdlib.Vec.vec(int)('Stdlib.Nat.nat.zero)"
    {|
open Stdlib

let main: int = Vec.head{int}{Nat.zero}(Vec.nil{int})
    |};

  print_summary ()
