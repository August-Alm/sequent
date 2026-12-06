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

  (* Test 11: An array is threaded through its operations and freed *)
  run_test ~libs
    ~name: "Array: sum of squares"
    ~expected: 285
    {|
open Stdlib
open Tuple

let squares(a: array(int))(i: int)(n: int): array(int) =
  if(i == n) then a else squares(Array.set(a)(i)(i * i))(i + 1)(n)

let sum(a: array(int))(i: int)(n: int)(acc: int): int =
  if(i == n) then (let _ = Array.free(a) in acc)
  else
    match Array.get(a)(i) with
    { mk_tuple(v)(a) => sum(a)(i + 1)(n)(acc + v)
    }

let main: int = sum(squares(Array.make(10)(0))(0)(10))(0)(10)(0)
    |};

  (* Test 12: Elements with blocks: get shares the element, set and free
    drop the one that was there *)
  run_test ~libs
    ~name: "Array: lists as elements"
    ~expected: 20
    {|
open Stdlib
open Tuple
open List

let upto(n: int): list(int) = if(n == 0) then nil else cons(n)(upto(n - 1))

let lists(a: array(list(int)))(i: int)(n: int): array(list(int)) =
  if(i == n) then a else lists(Array.set(a)(i)(upto(i)))(i + 1)(n)

let total(a: array(list(int)))(i: int)(n: int)(acc: int): int =
  if(i == n) then (let _ = Array.free(a) in acc)
  else
    match Array.get(a)(i) with
    { mk_tuple(xs)(a) => total(a)(i + 1)(n)(acc + sum(xs))
    }

let main: int = total(lists(Array.make(5)(nil))(0)(5))(0)(5)(0)
    |};

  (* Test 13: Functions as elements *)
  run_test ~libs
    ~name: "Array: functions as elements"
    ~expected: 42
    {|
open Stdlib
open Tuple

let main: int =
  let a = Array.make(2)(fun (x: int) => x + 1) in
  let a = Array.set(a)(1)(fun (x: int) => x * 2) in
  match Array.get(a)(0) with
  { mk_tuple(f)(a) =>
      match Array.get(a)(1) with
      { mk_tuple(g)(a) => let _ = Array.free(a) in f(1) + g(20)
      }
  }
    |};

  (* Test 14: The library checks an index when the program runs *)
  run_fail_test ~libs
    ~name: "Array: index out of bounds"
    ~expected: "aborted with code 1"
    {|
open Stdlib
open Tuple

let main: int =
  match Array.get(Array.make(3)(7))(3) with
  { mk_tuple(v)(a) => let _ = Array.free(a) in v
  }
    |};

  (* Test 15: A freed array is gone *)
  run_reject_test ~libs
    ~name: "Reject: array used after free"
    ~expected: "linear variable a must be used exactly once, but is used more than once"
    {|
open Stdlib
open Tuple

let main: int =
  let a = Array.make(3)(7) in
  let _ = Array.free(a) in
  match Array.get(a)(0) with
  { mk_tuple(v)(b) => let _ = Array.free(b) in v
  }
    |};

  (* Test 16: An array has to be freed *)
  run_reject_test ~libs
    ~name: "Reject: array that is never freed"
    ~expected: "linear variable b must be used exactly once, but is never used"
    {|
open Stdlib
open Tuple

let main: int =
  match Array.get(Array.make(3)(7))(0) with
  { mk_tuple(v)(b) => v
  }
    |};

  (* Test 17: An index below 0 *)
  run_fail_test ~libs
    ~name: "Array: negative index"
    ~expected: "aborted with code 1"
    {|
open Stdlib
open Tuple

let main: int =
  match Array.get(Array.make(3)(7))(0 - 1) with
  { mk_tuple(v)(a) => let _ = Array.free(a) in v
  }
    |};

  (* Test 18: A number of elements below 0 *)
  run_fail_test ~libs
    ~name: "Array: negative size"
    ~expected: "aborted with code 2"
    {|
open Stdlib

let main: int =
  let _ = Array.free(Array.make(0 - 2)(7)) in
  1
    |};

  (* Test 19: The array of ints, which knows its length *)
  run_test ~libs
    ~name: "IntArray: sum of squares"
    ~expected: 285
    {|
open Stdlib
open Tuple

let squares(a: int_array)(i: int)(n: int): int_array =
  if(i == n) then a else squares(IntArray.set(a)(i)(i * i))(i + 1)(n)

let sum(a: int_array)(i: int)(acc: int): int =
  match IntArray.length(a) with
  { mk_tuple(n)(a) =>
      if(i == n) then (let _ = IntArray.free(a) in acc)
      else
        match IntArray.get(a)(i) with
        { mk_tuple(v)(a) => sum(a)(i + 1)(acc + v)
        }
  }

let main: int = sum(squares(IntArray.make(10)(0))(0)(10))(0)(0)
    |};

  (* Test 20: Its indices are checked as well *)
  run_fail_test ~libs
    ~name: "IntArray: index out of bounds"
    ~expected: "aborted with code 1"
    {|
open Stdlib
open Tuple

let main: int =
  match IntArray.get(IntArray.make(4)(9))(4) with
  { mk_tuple(v)(a) => let _ = IntArray.free(a) in v
  }
    |};

  (* Test 21: A string is printed, and read through views while it is
    borrowed: a part, and a copy of the part *)
  run_test ~libs
    ~name: "Str: print, borrow, part and copy"
    ~expected: 3510
    ~output: "Hello\nellell"
    {|
open Stdlib
open Tuple

let total(v: Str.view)(i: int)(acc: int): int =
  if(i == Str.size(v)) then acc else total(v)(i + 1)(acc + Str.at(v)(i))

let main: int =
  let s = Str.make(6)(108) in
  let s = Str.set(s)(0)(72) in
  let s = Str.set(s)(1)(101) in
  let s = Str.set(s)(4)(111) in
  let s = Str.set(s)(5)(10) in
  let s = Str.print(s) in
  match Str.borrow(s)(fun(v: Str.view) =>
      let w = Str.part(v)(1)(3) in
      let _ = Str.show(w) in
      let c = Str.print(Str.copy(w)) in
      let _ = Str.free(c) in
      total(v)(0)(0) + Str.size(w) * 1000) with
  { mk_tuple(n)(s) => let _ = Str.free(s) in n
  }
    |};

  (* Test 22: A byte is 0 to 255: of a larger value the low byte is kept *)
  run_test ~libs
    ~name: "Str: bytes above 127, the low byte, the last byte"
    ~expected: 9255200
    {|
open Stdlib
open Tuple

let main: int =
  let s: string = Str.make(9)(255) in
  let s = Str.set(s)(8)(456) in
  match Str.get(s)(8) with
  { mk_tuple(x)(s) =>
      match Str.get(s)(7) with
      { mk_tuple(y)(s) =>
          match Str.length(s) with
          { mk_tuple(n)(s) =>
              let _ = Str.free(s) in
              x + y * 1000 + n * 1000000
          }
      }
  }
    |};

  (* Test 23: The bytes of a string are checked as the elements of an array *)
  run_fail_test ~libs
    ~name: "Str: byte out of bounds"
    ~expected: "aborted with code 1"
    {|
open Stdlib
open Tuple

let main: int =
  match Str.get(Str.make(3)(65))(3) with
  { mk_tuple(x)(s) => let _ = Str.free(s) in x
  }
    |};

  (* Test 24: Only an int leaves a borrow: a function that reads the view
    would read it after the string is gone *)
  run_reject_test ~libs
    ~name: "Reject: a function that reads a view leaves the borrow"
    ~expected: "view -> int ≠ Stdlib.Str.view -> int -> int"
    {|
open Stdlib
open Tuple

let main: int =
  match Str.borrow(Str.make(3)(65))(fun(v: Str.view) => fun(i: int) => Str.at(v)(i)) with
  { mk_tuple(g)(s) => let _ = Str.free(s) in g(0)
  }
    |};

  (* Test 25: The escapes of a string literal, and a character that takes
    two bytes. Io.print ends the string that it prints. *)
  run_test ~libs
    ~name: "String literal: escapes, printed by Io"
    ~expected: 5001710
    ~output: "tab\tquote\" backslash\\ \xc3\xa4 end\n"
    {|
open Stdlib
open Tuple

let total(v: Str.view)(i: int)(acc: int): int =
  if(i == Str.size(v)) then acc else total(v)(i + 1)(acc * 2 + Str.at(v)(i))

let main: int =
  let _ = Io.print("tab\tquote\" backslash\\ ä end\n") in
  let _ = Io.print("") in
  match Str.borrow("a\0\n\r\\")(fun(v: Str.view) => total(v)(0)(0) + 1000000 * Str.size(v)) with
  { mk_tuple(n)(s) => let _ = Str.free(s) in n
  }
    |};

  (* Test 26: The example of the readme, as it is in its file *)
  run_test ~libs
    ~name: "The example examples/hello.mc"
    ~expected: 14
    ~output: "Hello, world!\n"
    (In_channel.with_open_bin "examples/hello.mc" In_channel.input_all);

  (* Test 27: let (x, y) takes the pairs of the library apart, also where
    Tuple is not open *)
  run_test ~libs
    ~name: "let (x, y): the pairs of the library"
    ~expected: 285
    {|
open Stdlib

let squares(a: int_array)(i: int)(n: int): int_array =
  if(i == n) then a else squares(IntArray.set(a)(i)(i * i))(i + 1)(n)

let sum(a: int_array)(i: int)(n: int)(acc: int): int =
  if(i == n) then
    let _ = IntArray.free(a) in
    acc
  else
    let (v, a) = IntArray.get(a)(i) in
    sum(a)(i + 1)(n)(acc + v)

let main: int =
  let (k, a) = IntArray.length(squares(IntArray.make(10)(0))(0)(10)) in
  sum(a)(0)(k)(0)
    |};

  (* Test 28: With &, an array and a string stay under their names while
    they are read *)
  run_test ~libs
    ~name: "&: an array and a string that their calls give back"
    ~expected: 288098
    {|
open Stdlib

let squares(a: int_array)(i: int)(n: int): int_array =
  if(i == n) then a else squares(IntArray.set(a)(i)(i * i))(i + 1)(n)

let sum(a: int_array)(i: int)(n: int)(acc: int): int =
  if(i == n) then
    let _ = IntArray.free(a) in
    acc
  else
    let v = IntArray.get(&a)(i) in
    sum(a)(i + 1)(n)(acc + v)

let main: int =
  let a = squares(IntArray.make(10)(0))(0)(10) in
  let k = IntArray.length(&a) in
  let s = "abc" in
  let n: int = Str.length(&s) in
  let c = Str.get(&s)(1) in
  let _ = Str.free(s) in
  sum(a)(0)(k)(0) * 1000 + n * 1000 + c
    |};

  (* Test 29: The Float module: the area of the unit circle in 400 slices,
    and the C functions against each other *)
  run_test ~libs
    ~name: "Float: conversions and the C functions"
    ~expected: 31417
    {|
open Stdlib

let area(i: int)(n: int)(acc: float): float =
  if(i == n) then acc
  else
    let x = (Float.of_int(i) + 0.5) / Float.of_int(n) * 2.0 - 1.0 in
    area(i + 1)(n)(acc + Float.sqrt(1.0 - x * x) * 2.0 / Float.of_int(n))

let main: int =
  let pi = area(0)(400)(0.0) * 2.0 in
  let one = Float.sin(pi / 2.0) + Float.cos(pi / 2.0) in
  let e = Float.exp(Float.log(Float.pow(2.0)(0.5)) * 2.0) in
  Float.to_int(pi * 10000.0) + Float.to_int(one * 1000.0 + 0.5) - 1000
  + Float.to_int(e * 1000.0 + 0.5) - 2000
    |};

  (* Test 30: FloatArray: the squares of 0.5, 1.0, .., 10.0 *)
  run_test ~libs
    ~name: "FloatArray: make, set, get, length, free"
    ~expected: 385000
    {|
open Stdlib

let squares(a: float_array)(i: int)(n: int): float_array =
  if(i == n) then a
  else
    let x = Float.of_int(i + 1) / 2.0 in
    squares(FloatArray.set(a)(i)(x * x))(i + 1)(n)

let sum(a: float_array)(i: int)(n: int)(acc: float): float =
  if(i == n) then
    let _ = FloatArray.free(a) in
    acc
  else
    let x = FloatArray.get(&a)(i) in
    sum(a)(i + 1)(n)(acc + x)

let main: int =
  let a = squares(FloatArray.make(20)(0.0))(0)(20) in
  let n = FloatArray.length(&a) in
  let first = FloatArray.get(&a)(0) in
  Float.to_int(sum(a)(0)(n)(0.0) * 500.0) + Float.to_int(first * 4.0) * 26250
    |};

  (* Test 31: The library at float: lists, options, tuples and arrays *)
  run_test ~libs
    ~name: "Floats in List, Option, Tuple and Array"
    ~expected: 4725
    {|
open Stdlib

let scale(k: float): float -> float = fun x => x * k

let sum(xs: list(float)): float =
  match xs with
    { List.nil => 0.0
    ; List.cons(x)(rest) => x + sum(rest)
    }

let split(x: float): tuple(float)(float) =
  Tuple.mk_tuple{float}{float}(x / 2.0)(x * 2.0)

let main: int =
  let xs = List.cons{float}(7.0)(List.cons{float}(1.5)(List.cons{float}(0.25)(List.nil{float}))) in
  let ys = List.map{float}{float}(scale(2.0))(xs) in
  let o = Option.get_or{float}(0.0)(Option.map{float}{float}(fun x => x + 0.5)(Option.some{float}(sum(ys)))) in
  let (lo, hi) = split(o) in
  let arr = Array.make{float}(4)(lo) in
  let arr = Array.set{float}(arr)(2)(hi) in
  let x = Array.get{float}(&arr)(2) in
  let y = Array.get{float}(&arr)(3) in
  let _ = Array.free{float}(arr) in
  Float.to_int((x + y + o / 8.0) * 100.0)
    |};

  print_summary ()
