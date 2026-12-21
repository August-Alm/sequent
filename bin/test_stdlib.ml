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

let half(n: int): t(int) = if(n == 0) then none{int} else some{int}(n / 2)

let main: int =
  get_or{int}(0)(map{int}{int}(fun x => x + 1)(some{int}(20)))
  + get_or{int}(0)(bind{int}{int}(some{int}(40))(half))
  + (if(is_some(some(7))) then 1 else 0)
  + (if(is_some(bind(some(0))(half))) then 1 else 0)
    |};

  (* Test 3: Tuple, by qualified names only *)
  run_test ~libs
    ~name: "Tuple: projections and swap"
    ~expected: 42
    {|
let t: Stdlib.Tuple.t(int)(int) = Stdlib.Tuple.make{int}{int}(50)(8)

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
  let t = Tuple.make{int}{int}(40)(2) in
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
    ~name: "List: map, foldr and zip"
    ~expected: 42
    {|
open Stdlib
open List

let xs: list(int) = cons{int}(1)(cons{int}(2)(cons{int}(3)(nil{int})))

let weigh(t: Tuple.t(int)(int)): int =
  Tuple.first{int}{int}(t) * Tuple.second{int}{int}(t)

let main: int =
  sum(map{int}{int}(fun x => x * x)(xs))
  + foldr{int}{int}(fun x acc => x + acc)(0)(xs)
  + sum(map{Tuple.t(int)(int)}{int}(weigh)(zip{int}{int}(xs)(reverse{int}(xs))))
  + 12
    |};

  (* Test 8 *)
  run_test ~libs
    ~name: "Vec: head, tail and length"
    ~expected: 42
    {|
open Stdlib
open Nat

let two: Vec.t(int)(succ(succ(zero))) =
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

let one: Vec.t(int)(succ(zero)) = Vec.cons{int}{zero}(7)(Vec.nil{int})

let triple_sum(v: Vec.t(int)(succ(succ(zero)))): int =
  List.sum(Vec.to_list{int}{succ(succ(zero))}(
    Vec.map{int}{int}{succ(succ(zero))}(fun x => x * 3)(v)))

let main: int = triple_sum(Vec.append{int}{succ(zero)}{succ(zero)}(one)(one))
    |};

  (* Test 10: The type of head asks for a vector that is not empty *)
  run_reject_test ~libs
    ~name: "Reject: head of an empty vector"
    ~code: "E0308" ~line: 4
    ~shows: ["found Stdlib.Vec.t(int)('Stdlib.Nat.t.zero)";
             "note: this is argument 1 of `Stdlib.Vec.head`"]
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
    { make(v)(a) => sum(a)(i + 1)(n)(acc + v)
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
    { make(xs)(a) => total(a)(i + 1)(n)(acc + sum(xs))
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
  { make(f)(a) =>
      match Array.get(a)(1) with
      { make(g)(a) => let _ = Array.free(a) in f(1) + g(20)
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
  { make(v)(a) => let _ = Array.free(a) in v
  }
    |};

  (* Test 15: A freed array is gone *)
  run_reject_test ~libs
    ~name: "Reject: array used after free"
    ~code: "E0401" ~line: 6
    {|
open Stdlib
open Tuple

let main: int =
  let a = Array.make(3)(7) in
  let _ = Array.free(a) in
  match Array.get(a)(0) with
  { make(v)(b) => let _ = Array.free(b) in v
  }
    |};

  (* Test 16: An array has to be freed *)
  run_reject_test ~libs
    ~name: "Reject: array that is never freed"
    ~code: "E0402" ~line: 7
    {|
open Stdlib
open Tuple

let main: int =
  match Array.get(Array.make(3)(7))(0) with
  { make(v)(b) => v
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
  { make(v)(a) => let _ = Array.free(a) in v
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
  { make(n)(a) =>
      if(i == n) then (let _ = IntArray.free(a) in acc)
      else
        match IntArray.get(a)(i) with
        { make(v)(a) => sum(a)(i + 1)(acc + v)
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
  { make(v)(a) => let _ = IntArray.free(a) in v
  }
    |};

  (* Test 21: A byte is 0 to 255: of a larger value the low byte is kept *)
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
  { make(x)(s) =>
      match Str.get(s)(7) with
      { make(y)(s) =>
          match Str.length(s) with
          { make(n)(s) =>
              let _ = Str.free(s) in
              x + y * 1000 + n * 1000000
          }
      }
  }
    |};

  (* Test 22: The bytes of a string are checked as the elements of an array *)
  run_fail_test ~libs
    ~name: "Str: byte out of bounds"
    ~expected: "aborted with code 1"
    {|
open Stdlib
open Tuple

let main: int =
  match Str.get(Str.make(3)(65))(3) with
  { make(x)(s) => let _ = Str.free(s) in x
  }
    |};

  (* Test 23: The escapes of a string literal, and a character that takes
    two bytes. Io.print ends the string that it prints. *)
  run_test ~libs
    ~name: "String literal: escapes, printed by Io"
    ~expected: 5001710
    ~output: "tab\tquote\" backslash\\ \xc3\xa4 end\n"
    {|
open Stdlib

let total(s: string)(i: int)(n: int)(acc: int): tuple(int)(string) =
  if(i == n) then Tuple.make{int}{string}(acc)(s)
  else
    let c = Str.get(&s)(i) in
    total(s)(i + 1)(n)(acc * 2 + c)

let main: int =
  let _ = Io.print("tab\tquote\" backslash\\ ä end\n") in
  let _ = Io.print("") in
  let s = "a\0\n\r\\" in
  let n = Str.length(&s) in
  let sum = total(&s)(0)(n)(0) in
  let _ = Str.free(s) in
  sum + 1000000 * n
    |};

  (* Test 24: The example of the readme, as it is in its file *)
  run_test ~libs
    ~name: "The example examples/hello.mc"
    ~expected: 14
    ~output: "Hello, world!\n"
    (In_channel.with_open_bin "examples/hello.mc" In_channel.input_all);

  (* Test 25: let (x, y) takes the pairs of the library apart, also where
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

  (* Test 26: With &, an array and a string stay under their names while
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

  (* Test 27: The Float module: the area of the unit circle in 400 slices,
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

  (* Test 28: FloatArray: the squares of 0.5, 1.0, .., 10.0 *)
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

  (* Test 29: The library at float: lists, options, tuples and arrays *)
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
  Tuple.make{float}{float}(x / 2.0)(x * 2.0)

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

  (* Test 30: Files: a new one that is written and closed, then written at
    its end, and one that is emptied when it is created again. A string
    that is sent comes back. *)
  run_test ~libs
    ~name: "Io: create, send, write, append, close"
    ~expected: 530
    ~output: "again\nHello\n"
    ~files: [("out.txt", "Hello\nsecond line\nagain\nagain\nagain\n");
             ("other.txt", "")]
    {|
open Stdlib

let total(s: string)(i: int)(n: int)(acc: int): tuple(int)(string) =
  if(i == n) then Tuple.make{int}{string}(acc)(s)
  else
    let c = Str.get(&s)(i) in
    total(s)(i + 1)(n)(acc + c)

let lines(f: file)(line: string)(i: int): tuple(file)(string) =
  if(i == 0) then Tuple.make{file}{string}(f)(line)
  else
    let f = Io.send(f)(&line) in
    lines(f)(line)(i - 1)

let main: int =
  let s = "Hello\n" in
  let n = total(&s)(0)(6)(0) in
  let f = Io.create("out.txt") in
  let f = Io.send(f)(&s) in
  let f = Io.write(f)("") in
  let f = Io.write(f)("second line\n") in
  let _ = Io.close(f) in
  let f = Io.append("out.txt") in
  let (f, line) = lines(f)("again\n")(3) in
  let k = Str.length(&line) in
  let _ = Io.print(line) in
  let _ = Io.close(f) in
  let g = Io.create("other.txt") in
  let g = Io.write(g)("gone\n") in
  let _ = Io.close(g) in
  let g = Io.create("other.txt") in
  let _ = Io.close(g) in
  let _ = Io.print(s) in
  n + 14 + k
    |};

  (* Test 31: A file that cannot be opened ends the program: one without a
    name cannot *)
  run_fail_test ~libs
    ~name: "Io: a file that cannot be opened"
    ~expected: "aborted with code 4"
    {|
open Stdlib

let main: int =
  let f = Io.create("") in
  let _ = Io.close(f) in
  1
    |};

  (* Test 32: close ends a file *)
  run_reject_test ~libs
    ~name: "Reject: a file written after it is closed"
    ~code: "E0401" ~line: 5
    {|
open Stdlib

let main: int =
  let f = Io.create("out.txt") in
  let _ = Io.close(f) in
  let f = Io.write(f)("late\n") in
  let _ = Io.close(f) in
  1
    |};

  (* Test 33: and only close ends it *)
  run_reject_test ~libs
    ~name: "Reject: a file that is not closed"
    ~code: "E0402" ~line: 6
    {|
open Stdlib

let main: int =
  let f = Io.create("out.txt") in
  let f = Io.write(f)("never closed\n") in
  1
    |};

  (* Test 34: A file is read whole, and nothing is left to read then. A
    name without a file gives no file. *)
  run_test ~libs
    ~name: "Io: existing and read"
    ~expected: 1131208
    ~output: "first\nsecond\n"
    ~files: [("note.txt", "first\nsecond\n")]
    {|
open Stdlib

let total(s: string)(i: int)(n: int)(acc: int): tuple(int)(string) =
  if(i == n) then Tuple.make{int}{string}(acc)(s)
  else
    let c = Str.get(&s)(i) in
    total(s)(i + 1)(n)(acc + c)

let main: int =
  let f = Io.create("note.txt") in
  let f = Io.write(f)("first\nsecond\n") in
  let _ = Io.close(f) in
  let missing = match Io.existing("none.txt") with
    { Option.none => 1000000
    ; Option.some(g) => let _ = Io.close(g) in 0
    } in
  match Io.existing("note.txt") with
  { Option.none => 0
  ; Option.some(f) =>
      let s = Io.read(&f) in
      let rest = Io.read(&f) in
      let _ = Io.close(f) in
      let k = Str.length(&rest) in
      let _ = Str.free(rest) in
      let n = Str.length(&s) in
      let sum = total(&s)(0)(n)(0) in
      let _ = Io.print(s) in
      missing + k * 100000 + n * 10000 + sum
  }
    |};

  (* Test 35: The file that may be there is linear as a file is *)
  run_reject_test ~libs
    ~name: "Reject: a file that may be there is dropped"
    ~code: "E0402" ~line: 5
    {|
open Stdlib

let main: int =
  let _ = Io.existing("note.txt") in
  1
    |};

  (* Test 36: FloatArray: a new array of the doubles, a fold that shows its
    order, and the list in the order of the array *)
  run_test ~libs
    ~name: "FloatArray: map, foldr, to_list"
    ~expected: 853225
    {|
open Stdlib

let main: int =
  let b = FloatArray.set(FloatArray.make(3)(1.5))(1)(2.5) in
  let b = FloatArray.set(b)(2)(4.0) in
  let doubled = FloatArray.map(fun(x: float) => x * 2.0)(&b) in
  let s = FloatArray.foldr{float}(fun(x: float)(acc: float) => acc * 10.0 + x)(0.0)(&doubled) in
  let xs = FloatArray.to_list(&b) in
  let t = List.foldr{float}{float}(fun(x: float)(acc: float) => x + acc * 2.0)(0.0)(xs) in
  let _ = FloatArray.free(b) in
  let _ = FloatArray.free(doubled) in
  Float.to_int(s) * 1000 + Float.to_int(t * 10.0)
    |};

  (* Test 37: Array with elements that have blocks of their own: lists are
    mapped to their lengths and to longer lists. The new array is as long
    as the one it is made from. *)
  run_test ~libs
    ~name: "Array: map, foldr, to_list on lists"
    ~expected: 332143319
    {|
open Stdlib

let main: int =
  let one = List.cons{int}(1)(List.nil{int}) in
  let arr = Array.make{list(int)}(3)(one) in
  let arr = Array.set{list(int)}(arr)(1)(List.cons{int}(5)(List.cons{int}(6)(List.nil{int}))) in
  let arr = Array.set{list(int)}(arr)(2)(List.cons{int}(7)(List.cons{int}(8)(List.cons{int}(9)(List.nil{int})))) in
  let lengths = Array.map{list(int)}{int}(fun(xs: list(int)) => List.length{int}(xs))(&arr) in
  let longer = Array.map{list(int)}{list(int)}(fun(xs: list(int)) => List.cons{int}(9)(xs))(&arr) in
  let a = Array.foldr{int}{int}(fun(x: int)(acc: int) => acc * 10 + x)(0)(&lengths) in
  let b = Array.foldr{list(int)}{int}(fun(xs: list(int))(acc: int) => acc * 10 + List.length{int}(xs))(0)(&longer) in
  let all = Array.to_list{list(int)}(&arr) in
  let c = List.foldr{list(int)}{int}(fun(xs: list(int))(acc: int) => List.sum(xs) + acc * 2)(0)(all) in
  let n = Array.length{int}(&lengths) in
  let _ = Array.free{list(int)}(arr) in
  let _ = Array.free{int}(lengths) in
  let _ = Array.free{list(int)}(longer) in
  n * 100000000 + a * 100000 + b * 100 + c
    |};

  (* Test 38: Set: thirty elements in no order, twice: the table grows
    three times and has each element once. Then 21 are removed, and some
    that are not there. An empty set has nothing and loses nothing. *)
  run_test ~libs
    ~name: "Set: add, remove, mem, size, fold, to_list"
    ~expected: 300923105
    {|
open Stdlib

module IntSet = Set(Int)

let filled(s: IntSet.t)(i: int): IntSet.t =
  if(i == 30) then s else filled(IntSet.add(s)(i * 7 % 31))(i + 1)

let thinned(s: IntSet.t)(x: int): IntSet.t =
  if(20 < x) then s else thinned(IntSet.remove(s)(x))(x + 2)

--- How many elements are not after the one before them
let unordered(xs: list(int))(last: int): int =
  match xs with
  { List.nil => 0
  ; List.cons(x)(rest) => (if(last < x) then 0 else 1) + unordered(rest)(x)
  }

let flag(b: bool): int = if(b) then 1 else 0

let main: int =
  let none = IntSet.make() in
  let nothing = IntSet.mem(&none)(3) in
  let none = IntSet.remove(none)(3) in
  let _ = IntSet.free(none) in
  let s = filled(IntSet.make())(0) in
  let s = filled(s)(0) in
  let full = IntSet.size(&s) in
  let s = thinned(s)(0) in
  let s = thinned(s)(1 - 2) in
  let n = IntSet.size(&s) in
  let sum = IntSet.fold{int}(fun(x: int)(acc: int) => x + acc)(0)(&s) in
  let xs = IntSet.to_list(&s) in
  let a = IntSet.mem(&s)(24) in
  let b = IntSet.mem(&s)(23) in
  let c = IntSet.mem(&s)(20) in
  let d = IntSet.mem(&s)(30) in
  let _ = IntSet.free(s) in
  full * 10000000 + n * 100000 + sum * 100
  + unordered(xs)(0 - 1) * 50 + flag(nothing) * 20
  + flag(a) * 8 + flag(b) * 4 + flag(c) * 2 + flag(d)
    |};

  (* Test 39: Sets of two types in one program: points, which have blocks
    of their own, and floats. The fold shows the order. *)
  run_test ~libs
    ~name: "Set: of points and of floats"
    ~expected: 23211232255
    {|
open Stdlib

data point: type where
  { pt: int -> int -> point
  }

module Point = struct
  type t = point
  let less(p: point)(q: point): bool =
    let pt(a)(b) = p in
    let pt(c)(d) = q in
    if(a == c) then b < d else a < c
end

module Points = Set(Point)
module Numbers = Set(Float)

let weigh(p: point)(acc: int): int =
  let pt(a)(b) = p in
  acc * 100 + a * 10 + b

let main: int =
  let s = Points.make() in
  let s = Points.add(s)(pt(2)(1)) in
  let s = Points.add(s)(pt(1)(2)) in
  let s = Points.add(s)(pt(2)(3)) in
  let s = Points.add(s)(pt(1)(2)) in
  let s = Points.add(s)(pt(1)(1)) in
  let s = Points.remove(s)(pt(1)(1)) in
  let w = Points.fold{int}(weigh)(0)(&s) in
  let n = Points.size(&s) in
  let _ = Points.free(s) in
  let t = Numbers.add(Numbers.add(Numbers.add(Numbers.make())(2.5))(0.5))(2.5) in
  let m = Numbers.size(&t) in
  let total = Numbers.fold{float}(
    fun(x: float)(acc: float) => x + acc * 10.0
  )(0.0)(&t) in
  let _ = Numbers.free(t) in
  w * 100000 + n * 10000 + m * 1000 + Float.to_int(total * 10.0)
    |};

  (* Test 40: Dict: lists as the values of ints, where a key gets a new
    value and keys are removed, the first one and one after it, and an int
    as the value of a float *)
  run_test ~libs
    ~name: "Dict: add, remove, find, size, fold, to_list"
    ~expected: 5209354385
    {|
open Stdlib

module IntDict = Dict(Int)
module Prices = Dict(Float)

let ones(n: int): list(int) =
  if(n == 0) then List.nil{int} else List.cons{int}(1)(ones(n - 1))

let length_or(o: option(list(int)))(d: int): int =
  match o with
  { Option.none => d
  ; Option.some(xs) => List.length{int}(xs)
  }

let main: int =
  let d = IntDict.make{list(int)}() in
  let d = IntDict.add{list(int)}(d)(5)(ones(1)) in
  let d = IntDict.add{list(int)}(d)(1)(ones(2)) in
  let d = IntDict.add{list(int)}(d)(9)(ones(3)) in
  let d = IntDict.add{list(int)}(d)(5)(ones(4)) in
  let d = IntDict.add{list(int)}(d)(7)(ones(6)) in
  let d = IntDict.remove{list(int)}(d)(1) in
  let d = IntDict.remove{list(int)}(d)(4) in
  let d = IntDict.remove{list(int)}(d)(7) in
  let nine = IntDict.find{list(int)}(&d)(9) in
  let two = IntDict.find{list(int)}(&d)(2) in
  let n = IntDict.size{list(int)}(&d) in
  let w = IntDict.fold{list(int)}{int}(fun(k: int)(v: list(int))(acc: int) =>
      acc * 100 + k * 10 + List.length{int}(v))(0)(&d) in
  let pairs = IntDict.to_list{list(int)}(&d) in
  let first = match pairs with
    { List.nil => 0
    ; List.cons(p)(rest) => Tuple.first{int}{list(int)}(p)
    } in
  let _ = IntDict.free{list(int)}(d) in
  let p = Prices.add{int}(Prices.add{int}(Prices.make{int}())(2.5)(25))(0.5)(5) in
  let found = Prices.find{int}(&p)(0.5) in
  let cheap = Option.get_or{int}(0)(found) in
  let _ = Prices.free{int}(p) in
  first * 1000000000 + n * 100000000 + w * 1000
  + length_or(nine)(8) * 100 + length_or(two)(8) * 10 + cheap
    |};

  (* Test 41: The elements of a set are copied: a linear type has none *)
  run_reject_test ~libs
    ~name: "Reject: a set of strings"
    ~code: "E0504" ~line: 5
    {|
open Stdlib

module Text = struct
  type t = Str.t
  let less(x: Str.t)(y: Str.t): bool =
    let _ = Str.free(x) in
    let _ = Str.free(y) in
    false
end

module Texts = Set(Text)

let main: int = 1
    |};

  (* Test 42: Float.parse: each string that is its float sets one bit *)
  run_test ~libs
    ~name: "Float.parse: digits, a sign, and . or , as the marker"
    ~expected: 2047
    {|
open Stdlib

let is(s: string)(x: float)(bit: int): int =
  let o = Float.parse(&s) in
  let _ = Str.free(s) in
  match o with
  { Option.none => 0
  ; Option.some(y) => if(y == x) then bit else 0
  }

let main: int =
  is("12")(12.0)(1)
  + is("12.5")(12.5)(2)
  + is("12,5")(12.5)(4)
  + is("-3,25")(0.0 - 3.25)(8)
  + is(".5")(0.5)(16)
  + is("5.")(5.0)(32)
  + is("0.1")(0.1)(64)
  + is("3.14159")(3.14159)(128)
  + is("123456789.125")(123456789.125)(256)
  + is("-0")(0.0)(512)
  + is("007,250")(7.25)(1024)
    |};

  (* Test 43: Float.parse: each string that is no float sets one bit: / and
    : are the bytes before 0 and after 9. One bit is the sign of -0.0 *)
  run_test ~libs
    ~name: "Float.parse: none for what is not a float"
    ~expected: 32767
    {|
open Stdlib

let no(s: string)(bit: int): int =
  let o = Float.parse(&s) in
  let _ = Str.free(s) in
  match o with
  { Option.none => bit
  ; Option.some(y) => 0
  }

let negative_zero(s: string)(bit: int): int =
  let o = Float.parse(&s) in
  let _ = Str.free(s) in
  match o with
  { Option.none => 0
  ; Option.some(y) => if(Unsafe.bits_of_float(y) < 0) then bit else 0
  }

let main: int =
  no("")(1)
  + no("-")(2)
  + no(".")(4)
  + no("1.2.3")(8)
  + no("1,2.3")(16)
  + no("12a")(32)
  + no(" 12")(64)
  + no("1e5")(128)
  + no("+1")(256)
  + no("--1")(512)
  + no("1-")(1024)
  + no("-,")(2048)
  + negative_zero("-0.0")(4096)
  + no("1/2")(8192)
  + no("1:2")(16384)
    |};

  (* Test 44: Int.parse: each string that is its int sets one bit. The
    largest and the smallest int, and two next to where the room ends *)
  run_test ~libs
    ~name: "Int.parse: digits and a sign"
    ~expected: 1023
    {|
open Stdlib

let is(s: string)(x: int)(bit: int): int =
  let o = Int.parse(&s) in
  let _ = Str.free(s) in
  match o with
  { Option.none => 0
  ; Option.some(y) => if(y == x) then bit else 0
  }

let main: int =
  let tenth = 922337203685477580 in
  is("12")(12)(1)
  + is("-7")(0 - 7)(2)
  + is("0")(0)(4)
  + is("-0")(0)(8)
  + is("007")(7)(16)
  + is("9223372036854775807")(tenth * 10 + 7)(32)
  + is("-9223372036854775808")(0 - tenth * 10 - 8)(64)
  + is("1234567890123")(1234567890123)(128)
  + is("-922337203685477581")(0 - tenth - 1)(256)
  + is("9223372036854775799")((tenth - 1) * 10 + 9)(512)
    |};

  (* Test 45: Str.cmp: each pair that compares as it should sets one bit.
    A beginning of a string, 0 bytes inside, a byte above 127, and a first
    byte against a later one. The machine's memcmp gives a C int, and it
    stops at a byte outside of a string: the 20 against none. *)
  run_test ~libs
    ~name: "Str.cmp: -1, 0 or 1, and both strings back"
    ~expected: 16383
    {|
open Stdlib

let is(a: string)(b: string)(want: int)(bit: int): int =
  let (c, both) = Str.cmp(a)(b) in
  let (a, b) = both in
  let _ = Str.free(a) in
  let _ = Str.free(b) in
  if(c == want) then bit else 0

--- The two strings come back as they went in
let kept(bit: int): int =
  let (c, both) = Str.cmp("abc")("abd") in
  let (a, b) = both in
  let x = Str.get(&a)(2) in
  let y = Str.get(&b)(2) in
  let _ = Str.free(a) in
  let _ = Str.free(b) in
  if(c == 0 - 1 && x == 99 && y == 100) then bit else 0

let main: int =
  is("abc")("abd")(0 - 1)(1)
  + is("abd")("abc")(1)(2)
  + is("abc")("abc")(0)(4)
  + is("ab")("abc")(0 - 1)(8)
  + is("abc")("ab")(1)(16)
  + is("")("")(0)(32)
  + is("")("a")(0 - 1)(64)
  + is("a\0b")("a\0c")(0 - 1)(128)
  + is("a\0")("a")(1)(256)
  + is(Str.make(1)(200))(Str.make(1)(100))(1)(512)
  + is("ba")("ab")(1)(1024)
  + is("b")("abc")(1)(2048)
  + kept(4096)
  + is(Str.make(20)(0))("")(1)(8192)
    |};

  (* Test 46: Two strings are lent for one lifetime and read with its key.
    That the lifetime is over gives both back *)
  run_test ~libs
    ~name: "Lending: two strings in one lifetime"
    ~expected: 294295
    {|
open Stdlib

let sum{l: lifetime}(n: Life.now(l))(v: LentStr.share(l))(i: int)(k: int)
    (acc: int): tuple(int)(Life.now(l)) =
  if(i == k) then Tuple.make{int}{Life.now(l)}(acc)(n)
  else
    let c = Bytes.at(&n)(v)(i) in
    sum(n)(v)(i + 1)(k)(acc + c)

let main: int =
  let s = "abc" in
  let t = "abd" in
  let Life.begun(n) = Life.start() in
  let (v, lent_s) = LentStr.lend(s) in
  let (w, lent_t) = LentStr.lend(t) in
  let a = sum(&n)(v)(0)(3)(0) in
  let b = sum(&n)(w)(0)(3)(0) in
  let e = Life.finish(n) in
  let _ = Str.free(Borrow.reclaim(lent_s)(e)) in
  let _ = Str.free(Borrow.reclaim(lent_t)(e)) in
  a * 1000 + b
    |};

  (* Test 47: A writer is lent on to read for a shorter lifetime, comes
    back when that is over, and writes again *)
  run_test ~libs
    ~name: "Lending: write, relend, read, write"
    ~expected: 120099120
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(na) = Life.start() in
  let (m, lent) = LentStr.lend_mut(s) in
  let (m, na) = Bytes.set(na)(m)(0)(120) in
  let Life.begun(nb) = Life.start() in
  let (v, back) = LentStr.relend(m) in
  let n = Life.both(nb)(na) in
  let c0 = Bytes.at(&n)(v)(0) in
  let c2 = Bytes.at(&n)(v)(2) in
  let (nb, na) = Life.apart(n) in
  let m = Borrow.reclaim(back)(Life.finish(nb)) in
  let (m, na) = Bytes.set(na)(m)(2)(c0) in
  let _ = LentStr.drop(m) in
  let s = Borrow.reclaim(lent)(Life.finish(na)) in
  let c = Str.get(&s)(2) in
  let _ = Str.free(s) in
  c0 * 1000000 + c2 * 1000 + c
    |};

  (* Test 48: One digit for each comparison, plus 1: a byte that differs
    where the shorter string is the greater, the same string, a beginning
    of a string, and 20 bytes against none both ways, where a longer
    comparison leaves the string. The copy lives on, and its last byte
    is read *)
  run_test ~libs
    ~name: "Lending: Bytes.cmp, size and copy"
    ~expected: 40210220100
    {|
open Stdlib

let main: int =
  let a = "abcd" in
  let b = "abd" in
  let zeros = Str.make(20)(0) in
  let none = "" in
  let Life.begun(n) = Life.start() in
  let (v, lent_a) = LentStr.lend(a) in
  let (w, lent_b) = LentStr.lend(b) in
  let (z, lent_zeros) = LentStr.lend(zeros) in
  let (o, lent_none) = LentStr.lend(none) in
  let less = Bytes.cmp(&n)(v)(w) in
  let more = Bytes.cmp(&n)(w)(v) in
  let same = Bytes.cmp(&n)(v)(v) in
  let digits = (less + 1) * 100 + (more + 1) * 10 + same + 1 in
  let shorter = Bytes.cmp(&n)(o)(v) in
  let longer = Bytes.cmp(&n)(v)(o) in
  let digits = digits * 100 + (shorter + 1) * 10 + longer + 1 in
  let past = Bytes.cmp(&n)(z)(o) in
  let before = Bytes.cmp(&n)(o)(z) in
  let digits = digits * 100 + (past + 1) * 10 + before + 1 in
  let k = Bytes.size(&n)(v) in
  let twin = Bytes.copy(&n)(v) in
  let e = Life.finish(n) in
  let _ = Str.free(Borrow.reclaim(lent_a)(e)) in
  let _ = Str.free(Borrow.reclaim(lent_b)(e)) in
  let _ = Str.free(Borrow.reclaim(lent_zeros)(e)) in
  let _ = Str.free(Borrow.reclaim(lent_none)(e)) in
  let d = Str.get(&twin)(3) in
  let _ = Str.free(twin) in
  k * 10000000000 + digits * 1000 + d
    |};

  (* Test 49: As test 47, for an array of ints *)
  run_test ~libs
    ~name: "Lending: an array of ints"
    ~expected: 3120007120
    {|
open Stdlib

let main: int =
  let a = IntArray.make(3)(7) in
  let Life.begun(na) = Life.start() in
  let (m, lent) = LentIntArray.lend_mut(a) in
  let (m, na) = Ints.set(na)(m)(0)(120) in
  let Life.begun(nb) = Life.start() in
  let (v, back) = LentIntArray.relend(m) in
  let n = Life.both(nb)(na) in
  let c0 = Ints.get(&n)(v)(0) in
  let c2 = Ints.get(&n)(v)(2) in
  let k = Ints.length(&n)(v) in
  let (nb, na) = Life.apart(n) in
  let m = Borrow.reclaim(back)(Life.finish(nb)) in
  let (m, na) = Ints.set(na)(m)(2)(c0) in
  let _ = LentIntArray.drop(m) in
  let a = Borrow.reclaim(lent)(Life.finish(na)) in
  let c = IntArray.get(&a)(2) in
  let _ = IntArray.free(a) in
  k * 1000000000 + c0 * 1000000 + c2 * 1000 + c
    |};

  (* Test 50: A writer of an array of floats turns into a share *)
  run_test ~libs
    ~name: "Lending: an array of floats"
    ~expected: 2225375
    {|
open Stdlib

let main: int =
  let a = FloatArray.make(2)(1.5) in
  let Life.begun(n) = Life.start() in
  let (m, lent) = LentFloatArray.lend_mut(a) in
  let (m, n) = Floats.set(n)(m)(1)(2.25) in
  let v = LentFloatArray.share(m) in
  let x0 = Floats.get(&n)(v)(0) in
  let x1 = Floats.get(&n)(v)(1) in
  let k = Floats.length(&n)(v) in
  let a = Borrow.reclaim(lent)(Life.finish(n)) in
  let back = FloatArray.get(&a)(1) in
  let _ = FloatArray.free(a) in
  k * 1000000 + Float.to_int(back * 100.0) * 1000
  + Float.to_int((x0 + x1) * 100.0)
    |};

  (* Test 51: The steps of a do block pass the key on unseen *)
  run_test ~libs
    ~name: "Lending: a do block of Bo"
    ~expected: 97098
    {|
open Stdlib

let at{l: lifetime}(v: LentStr.share(l))(i: int): Bo.t(l)(int) =
  Bo.lift(fun(n: Life.now(l)) =o Bytes.at(n)(v)(i))

let first_two{l: lifetime}(v: LentStr.share(l)): Bo.t(l)(int) =
  do Bo {
    let! a = at(v)(0) in
    let! b = at(v)(1) in
    return! a * 1000 + b
  }

let main: int =
  let s = "abc" in
  let Life.begun(n) = Life.start() in
  let (v, x) = LentStr.lend(s) in
  let r = Bo.run(&n)(first_two(v)) in
  let _ = Str.free(Borrow.reclaim(x)(Life.finish(n))) in
  r
    |};

  (* Test 52: The first read ties the share to its lifetime *)
  run_reject_test ~libs
    ~name: "Reject: a read with the key of another lifetime"
    ~code: "E0308" ~line: 10
    ~shows: ["expected Stdlib.LentStr.share(l), found Stdlib.LentStr.share(l)"]
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(n1) = Life.start() in
  let Life.begun(n2) = Life.start() in
  let (v, x) = LentStr.lend(s) in
  let a = Bytes.at(&n1)(v)(0) in
  let b = Bytes.at(&n2)(v)(0) in
  let _ = Life.finish(n2) in
  let _ = Str.free(Borrow.reclaim(x)(Life.finish(n1))) in
  a + b
    |};

  (* Test 53: The key is gone when the lifetime is over *)
  run_reject_test ~libs
    ~name: "Reject: a read after the lifetime is over"
    ~code: "E0401" ~line: 6
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(n) = Life.start() in
  let (v, x) = LentStr.lend(s) in
  let _ = Str.free(Borrow.reclaim(x)(Life.finish(n))) in
  let (c, n) = Bytes.at(n)(v)(0) in
  let _ = Life.finish(n) in
  c
    |};

  (* Test 54: What is lent has to come back *)
  run_reject_test ~libs
    ~name: "Reject: a lent string that is never reclaimed"
    ~code: "E0402" ~line: 7
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(n) = Life.start() in
  let (v, x) = LentStr.lend(s) in
  let a = Bytes.at(&n)(v)(0) in
  let e = Life.finish(n) in
  a
    |};

  (* Test 55: A writer that is lent on is gone until it comes back *)
  run_reject_test ~libs
    ~name: "Reject: a write while the writer is lent on"
    ~code: "E0401" ~line: 7
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(na) = Life.start() in
  let (m, lent) = LentStr.lend_mut(s) in
  let Life.begun(nb) = Life.start() in
  let (v, back) = LentStr.relend(m) in
  let (m, na) = Bytes.set(na)(m)(0)(120) in
  let n = Life.both(nb)(na) in
  let c0 = Bytes.at(&n)(v)(0) in
  let (nb, na) = Life.apart(n) in
  let m2 = Borrow.reclaim(back)(Life.finish(nb)) in
  let _ = LentStr.drop(m) in
  let _ = LentStr.drop(m2) in
  let _ = Str.free(Borrow.reclaim(lent)(Life.finish(na))) in
  c0
    |};

  (* Test 56: The share of a writer needs the keys of both lifetimes *)
  run_reject_test ~libs
    ~name: "Reject: a read after the shorter lifetime is over"
    ~code: "E0308" ~line: 12
    ~shows: ["expected Stdlib.LentStr.share(l), found \
              Stdlib.LentStr.share('Stdlib.Life.lifetime.meet(l)(l))"]
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(na) = Life.start() in
  let (m, lent) = LentStr.lend_mut(s) in
  let Life.begun(nb) = Life.start() in
  let (v, back) = LentStr.relend(m) in
  let m = Borrow.reclaim(back)(Life.finish(nb)) in
  let (m, na) = Bytes.set(na)(m)(0)(120) in
  let c0 = Bytes.at(&na)(v)(0) in
  let _ = LentStr.drop(m) in
  let _ = Str.free(Borrow.reclaim(lent)(Life.finish(na))) in
  c0
    |};

  (* Test 57: A share is to read *)
  run_reject_test ~libs
    ~name: "Reject: a write through a share"
    ~code: "E0308" ~line: 8
    ~shows: ["expected Stdlib.LentStr.mut(l), found Stdlib.LentStr.share("]
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(n) = Life.start() in
  let (v, x) = LentStr.lend(s) in
  let (v, n) = Bytes.set(n)(v)(0)(120) in
  let _ = Str.free(Borrow.reclaim(x)(Life.finish(n))) in
  0
    |};

  (* Test 58: The library checks an index when the program runs *)
  run_fail_test ~libs
    ~name: "Lending: index out of bounds"
    ~expected: "aborted with code 1"
    {|
open Stdlib

let main: int =
  let s = "abc" in
  let Life.begun(n) = Life.start() in
  let (v, x) = LentStr.lend(s) in
  let a = Bytes.at(&n)(v)(3) in
  let _ = Str.free(Borrow.reclaim(x)(Life.finish(n))) in
  a
    |};

  (* Test 59: A loop in Bo. sum gives a computation after a test only, so
    it takes the key itself: with a closure for each byte the machine
    would run out of steps *)
  run_test ~libs
    ~name: "Lending: a loop in Bo over 800 bytes"
    ~expected: 77600
    {|
open Stdlib

let at{l: lifetime}(v: LentStr.share(l))(i: int): bo(l)(int) =
  Bo.lift(fun(n: Life.now(l)) =o Bytes.at(n)(v)(i))

let sum{l: lifetime}(v: LentStr.share(l))(i: int)(k: int)(acc: int)
    : bo(l)(int) =
  if(i == k) then Bo.return(acc)
  else
    do Bo {
      let! c = at(v)(i) in
      sum(v)(i + 1)(k)(acc + c)
    }

let main: int =
  let s = Str.make(800)(97) in
  let Life.begun(n) = Life.start() in
  let (v, x) = LentStr.lend(s) in
  let total = Bo.run(&n)(sum(v)(0)(800)(0)) in
  let _ = Str.free(Borrow.reclaim(x)(Life.finish(n))) in
  total
    |};

  (* Test 60: A definition that does something before it gives its
    function does it where it is called, not where the function is: in a
    let, in the call that gives the function, in a test and in a match *)
  run_test ~libs
    ~name: "Arity: work before the function stays at the call"
    ~expected: 6567
    ~output: "made\nmade\ntested\nmatched\nbetween\n"
    {|
open Stdlib

let noisy(x: int): int -> int =
  let _ = Io.print("made\n") in
  fun(y: int) => if(y < 0) then noisy(x)(0) else x + y

--- Its function comes from a call
let again(x: int): int -> int =
  if(x < 0) then again(0) else noisy(x)

let loud(x: int): int =
  let _ = Io.print("tested\n") in
  x

--- Its test does something
let choosy(x: int): int -> int =
  if(loud(x) < 0) then fun(y: int) => choosy(0)(y) else fun(y: int) => x * y

let seen(x: int): option(int) =
  let _ = Io.print("matched\n") in
  Option.some(x)

--- and so does what it matches on
let fussy(x: int): int -> int =
  match seen(x) with
  { Option.none => fun(y: int) => fussy(0)(y)
  ; Option.some(z) => fun(y: int) => z - y
  }

let main: int =
  let f = noisy(1) in
  let g = again(2) in
  let h = choosy(3) in
  let i = fussy(9) in
  let _ = Io.print("between\n") in
  f(2) + f(3) + g(4) * 10 + h(5) * 100 + i(4) * 1000
    |};

  (* Test 61: The arguments of a call that gives too few are evaluated
    once and in their order, before the function of the others is there.
    That is a function of the missing ones only: slow is called with two *)
  run_test ~libs
    ~name: "Arity: the arguments of a call with too few"
    ~expected: 8742
    ~output: "first\nsecond\nmade\nbetween\n"
    {|
open Stdlib

let add3(a: int)(b: int)(c: int): int =
  if(c < 0) then add3(a)(b)(0) else a + b * 10 + c * 100

let first(x: int): int =
  let _ = Io.print("first\n") in
  x

let second(x: int): int =
  let _ = Io.print("second\n") in
  x

--- Takes two arguments, and then gives a function
let slow(a: int)(b: int): int -> int =
  let _ = Io.print("made\n") in
  fun(c: int) => if(c < 0) then slow(a)(b)(0) else a + b + c

let main: int =
  let f = add3(first(1))(second(2)) in
  let g = slow(1) in
  let h = g(2) in
  let _ = Io.print("between\n") in
  f(3) + f(4) + h(5) * 1000
    |};

  (* Test 62: The arguments that a program is run with: how many, with its
    name, which is the first, one as a string and one as an int *)
  run_test ~libs
    ~name: "Io: the arguments of the program"
    ~arguments: ["prog"; "42"; "hello"]
    ~expected: 304205
    ~output: "helloprog"
    {|
open Stdlib

let main: int =
  let s = Io.argv_str(2) in
  let n = Str.length(&s) in
  let _ = Io.print(s) in
  let _ = Io.print(Io.argv_str(0)) in
  Io.argc() * 100000 + Io.argv_int(1) * 100 + n
    |};

  (* Test 63: An argument that is not there ends the program *)
  run_fail_test ~libs
    ~name: "Io: an argument that is not there"
    ~arguments: ["prog"; "42"; "hello"]
    ~expected: "aborted with code 1"
    {|
open Stdlib

let main: int =
  let s = Io.argv_str(3) in
  let n = Str.length(&s) in
  let _ = Str.free(s) in
  n
    |};

  (* Test 64: and so does one that is to be an int and is none *)
  run_fail_test ~libs
    ~name: "Io: an argument that is no int"
    ~arguments: ["prog"; "42"; "hello"]
    ~expected: "aborted with code 5"
    {|
open Stdlib

let main: int = Io.argv_int(2)
    |};

  (* Test 65: The arrays are a sealed manifest type with a parameter. By
    either of its names it is the hidden type of a package *)
  run_test ~libs
    ~name: "Array: the type of arrays as the hidden type of a package"
    ~expected: 16
    {|
open Stdlib

data arrays: type where
  { pack: {lin t: type -> type}
      ({a} int -> a -> t(a))
      -> ({a} t(a) -> int -o Tuple.t(a)(t(a)))
      -> ({a} t(a) -> unit)
      -> arrays
  }

let std(u: unit): arrays = pack{Array.t}(Array.make)(Array.get)(Array.free)
let named(u: unit): arrays = pack{array}(Array.make)(Array.get)(Array.free)

let use(p: arrays)(n: int): int =
  match p with
  { pack{t}(make)(get)(free) =>
      let arr = make{int}(3)(n) in
      let (x, arr) = get{int}(arr)(1) in
      let _ = free{int}(arr) in
      x
  }

let main: int = use(std(()))(7) + use(named(()))(9)
    |};

  (* Test 66: and so are the dictionaries that a functor gives *)
  run_test ~libs
    ~name: "Dict: the type of dictionaries as the hidden type of a package"
    ~expected: 42
    {|
open Stdlib

module IntDict = Dict(Int)

data dicts: type where
  { pack: {lin t: type -> type}
      ({a} unit -> t(a))
      -> ({a} t(a) -> int -o a -o t(a))
      -> ({a} t(a) -> int -o Tuple.t(Option.t(a))(t(a)))
      -> ({a} t(a) -> unit)
      -> dicts
  }

let std(u: unit): dicts =
  pack{IntDict.t}(fun{a}(u: unit) => IntDict.make{a}())
    (IntDict.add)(IntDict.find)(IntDict.free)

let or_zero(o: option(int)): int =
  match o with
  { Option.none => 0
  ; Option.some(x) => x
  }

let use(p: dicts): int =
  match p with
  { pack{t}(make)(add)(find)(free) =>
      let d = make{int}(()) in
      let d = add{int}(d)(3)(40) in
      let d = add{int}(d)(4)(2) in
      let (x, d) = find{int}(d)(3) in
      let (y, d) = find{int}(d)(4) in
      let (z, d) = find{int}(d)(5) in
      let _ = free{int}(d) in
      or_zero(x) + or_zero(y) + or_zero(z)
  }

let main: int = use(std(()))
    |};

  (* Test 67: The arrays are linear: the hidden type is bound with lin *)
  run_reject_test ~libs
    ~name: "Reject: the type of arrays hidden as an unrestricted type"
    ~code: "E0411" ~line: 9
    ~shows: ["the linear type Stdlib.Array.t"]
    {|
open Stdlib

data arrays: type where
  { pack: {t: type -> type} ({a} int -> a -> t(a)) -> ({a} t(a) -> unit) -> arrays
  }

let main: int =
  match pack{Array.t}(Array.make)(Array.free) with
  { pack{t}(make)(free) => 0
  }
    |};

  (* Test 68: Modules of the library as values, at signatures of the
    program: the arrays, and the dictionaries that a functor gives *)
  run_test ~libs
    ~name: "Modules of the library as values"
    ~expected: 49
    {|
open Stdlib

module IntDict = Dict(Int)

signature ARRAYS = sig
  type lin t: type -> type
  val make{a}(n: int)(init: a): t(a)
  val get{a}(arr: t(a))(i: int): Tuple.t(a)(t(a))
  val free{a}(arr: t(a)): unit
end

signature TABLE = sig
  type lin t: type -> type
  val make{a}(): t(a)
  val add{a}(d: t(a))(k: int)(v: a): t(a)
  val find{a}(d: t(a))(k: int): Tuple.t(Option.t(a))(t(a))
  val free{a}(d: t(a)): unit
end

let first(p: (module ARRAYS)): int =
  let module A = (val p: ARRAYS) in
  let arr = A.make{int}(3)(7) in
  let (x, arr) = A.get{int}(arr)(1) in
  let _ = A.free{int}(arr) in
  x

let or_zero(o: option(int)): int =
  match o with
  { Option.none => 0
  ; Option.some(x) => x
  }

let lookup(p: (module TABLE)): int =
  let module T = (val p: TABLE) in
  let d = T.make{int}() in
  let d = T.add{int}(d)(3)(40) in
  let d = T.add{int}(d)(4)(2) in
  let (x, d) = T.find{int}(d)(3) in
  let (y, d) = T.find{int}(d)(4) in
  let _ = T.free{int}(d) in
  or_zero(x) + or_zero(y)

let main: int = first((module Array: ARRAYS)) + lookup((module IntDict: TABLE))
    |};

  (* Test 69: Int.to_str: each int that is written as it should be sets one
    bit, and so does each that Int.parse reads back as it was *)
  run_test ~libs
    ~name: "Int.to_str: the digits that Int.parse reads"
    ~expected: 4095
    {|
open Stdlib

let is(x: int)(want: string)(bit: int): int =
  let (c, both) = Str.cmp(Int.to_str(x))(want) in
  let (a, b) = both in
  let _ = Str.free(a) in
  let _ = Str.free(b) in
  if(c == 0) then bit else 0

let back(x: int)(bit: int): int =
  let s = Int.to_str(x) in
  let o = Int.parse(&s) in
  let _ = Str.free(s) in
  match o with
  { Option.none => 0
  ; Option.some(y) => if(y == x) then bit else 0
  }

let main: int =
  let tenth = 922337203685477580 in
  is(0)("0")(1)
  + is(7)("7")(2)
  + is(0 - 7)("-7")(4)
  + is(10)("10")(8)
  + is(0 - 100)("-100")(16)
  + is(1234567890123)("1234567890123")(32)
  + is(tenth * 10 + 7)("9223372036854775807")(64)
  + is(0 - tenth * 10 - 8)("-9223372036854775808")(128)
  + back(0)(256)
  + back(0 - 1)(512)
  + back(tenth * 10 + 7)(1024)
  + back(0 - tenth * 10 - 8)(2048)
    |};

  (* Test 70: Array with elements that have blocks of their own: made by a
    function of the index, folded from either end, and ended by a map in
    place, by either fold and as a list *)
  run_test ~libs
    ~name: "Array: make_with, foldl, foldr, and those that end the array"
    ~expected: 5177435
    {|
open Stdlib

let upto(n: int)(tail: list(int)): list(int) =
  if(n == 0) then tail else upto(n - 1)(List.cons{int}(n)(tail))

let lengths(xs: list(int))(acc: int): int = acc * 10 + List.length{int}(xs)

let main: int =
  let arr = Array.make_with{list(int)}(4)(fun(i: int) => upto(i + 1)(List.nil{int})) in
  let l = Array.foldl{list(int)}{int}(lengths)(0)(&arr) in
  let r = Array.foldr{list(int)}{int}(lengths)(0)(&arr) in
  let sums = Array.map_free{list(int)}{int}(fun(xs: list(int)) => List.sum(xs))(arr) in
  let s = Array.foldl{int}{int}(fun(x: int)(acc: int) => acc * 100 + x)(0)(&sums) in
  let t = List.foldr{int}{int}(fun(x: int)(acc: int) => x + acc * 2)(0)(Array.to_list_free{int}(sums)) in
  let more = Array.map_free{list(int)}{list(int)}(fun(xs: list(int)) => List.cons{int}(0)(xs))(
    Array.make_with{list(int)}(3)(fun(i: int) => upto(i + 2)(List.nil{int}))) in
  let fl = Array.foldl_free{list(int)}{int}(lengths)(0)(more) in
  let again = Array.make_with{list(int)}(3)(fun(i: int) => upto(i + 2)(List.nil{int})) in
  let fr = Array.foldr_free{list(int)}{int}(lengths)(0)(again) in
  l + r * 3 + s * 5 + t * 7 + fl * 11 + fr * 13
    |};

  (* Test 71 *)
  run_test ~libs
    ~name: "IntArray: make_with, foldl, foldr, and those that end the array"
    ~expected: 30241
    {|
open Stdlib

let main: int =
  let a = IntArray.make_with(5)(fun(i: int) => i * i) in
  let l = IntArray.foldl{int}(fun(x: int)(acc: int) => acc * 3 + x)(0)(&a) in
  let r = IntArray.foldr{int}(fun(x: int)(acc: int) => acc * 3 + x)(0)(&a) in
  let b = IntArray.map_free(fun(x: int) => x + 1)(a) in
  let n = IntArray.length(&b) in
  let xs = IntArray.to_list(&b) in
  let x = List.foldr{int}{int}(fun(v: int)(acc: int) => v + acc * 2)(0)(xs) in
  let fl = IntArray.foldl_free{int}(fun(v: int)(acc: int) => acc * 2 + v)(0)(b) in
  let c = IntArray.make_with(3)(fun(i: int) => 10 - i) in
  let fr = IntArray.foldr_free{int}(fun(v: int)(acc: int) => acc * 2 + v)(0)(c) in
  let ys = IntArray.to_list_free(IntArray.make_with(4)(fun(i: int) => i + 1)) in
  let y = List.foldl{int}{int}(fun(v: int)(acc: int) => v + acc * 10)(0)(ys) in
  l + r * 3 + n * 5 + x * 7 + fl * 11 + fr * 13 + y * 17
    |};

  (* Test 72 *)
  run_test ~libs
    ~name: "FloatArray: make_with, foldl, foldr, and those that end the array"
    ~expected: 92554
    {|
open Stdlib

let main: int =
  let a = FloatArray.make_with(4)(fun(i: int) => Float.of_int(i) * 0.5) in
  let l = FloatArray.foldl{float}(fun(x: float)(acc: float) => acc * 10.0 + x)(0.0)(&a) in
  let r = FloatArray.foldr{float}(fun(x: float)(acc: float) => acc * 10.0 + x)(0.0)(&a) in
  let b = FloatArray.map_free(fun(x: float) => x * 4.0)(a) in
  let xs = FloatArray.to_list(&b) in
  let x = List.foldr{float}{float}(fun(v: float)(acc: float) => v + acc * 2.0)(0.0)(xs) in
  let fl = FloatArray.foldl_free{float}(fun(v: float)(acc: float) => acc * 10.0 + v)(0.0)(b) in
  let c = FloatArray.make_with(3)(fun(i: int) => Float.of_int(i) + 1.5) in
  let fr = FloatArray.foldr_free{float}(fun(v: float)(acc: float) => acc * 10.0 + v)(0.0)(c) in
  let ys = FloatArray.to_list_free(FloatArray.make_with(3)(fun(i: int) => Float.of_int(i) * 2.0)) in
  let y = List.foldl{float}{float}(fun(v: float)(acc: float) => v + acc * 10.0)(0.0)(ys) in
  Float.to_int(l * 10.0) + Float.to_int(r * 10.0) * 3 + Float.to_int(x) * 5
  + Float.to_int(fl) * 7 + Float.to_int(fr * 10.0) * 11 + Float.to_int(y) * 13
    |};

  (* Test 73: map_free ends the array that it is given *)
  run_reject_test ~libs
    ~name: "Reject: array used after map_free"
    ~code: "E0401" ~line: 5
    {|
open Stdlib

let main: int =
  let a = IntArray.make(3)(1) in
  let b = IntArray.map_free(fun(x: int) => x + 1)(a) in
  let _ = IntArray.free(a) in
  let _ = IntArray.free(b) in
  1
    |};

  (* Test 74: Stringbuilder: bytes and strings one after the other. The
    room grows by doubling, to what a long string needs, and once more
    when it is exactly full. A string that is written comes back, or is
    freed. *)
  run_test ~libs
    ~name: "Stringbuilder: add, write, write_free, to_str"
    ~expected: 151152
    ~output: "abcdefghijklmnopqrstuvwxyzabcdefghijklmn-and-abc-and--and-; a \
              string that is longer than all the room there was so far, so \
              that the room is made for it\n"
    {|
open Stdlib

--- The letters a to z, again and again: those from i up to n
let letters(b: Stringbuilder.t)(i: int)(n: int): Stringbuilder.t =
  if(i == n) then b
  else letters(Stringbuilder.add(b)(97 + i % 26))(i + 1)(n)

let main: int =
  let b = letters(Stringbuilder.make())(0)(40) in
  let s = "-and-" in
  let b = Stringbuilder.write(b)(&s) in
  let b = letters(b)(0)(3) in
  let b = Stringbuilder.write(b)(&s) in
  let b = Stringbuilder.write_free(b)(s) in
  let b = Stringbuilder.write_free(b)("; a string that is longer than all the room there was so far, so that the room is made for it") in
  let n = Stringbuilder.length(&b) in
  let b = Stringbuilder.add(b)(10) in
  let r = Stringbuilder.to_str(b) in
  let k = Str.length(&r) in
  let _ = Io.print(r) in
  n * 1000 + k
    |};

  (* Test 75: A builder without bytes is the empty string; an empty string
    adds nothing; a builder can be freed *)
  run_test ~libs
    ~name: "Stringbuilder: empty, and free"
    ~expected: 12121
    {|
open Stdlib

let main: int =
  let e = Stringbuilder.to_str(Stringbuilder.make()) in
  let n = Str.length(&e) in
  let _ = Str.free(e) in
  let b = Stringbuilder.add(Stringbuilder.make())(65) in
  let k = Stringbuilder.length(&b) in
  let _ = Stringbuilder.free(b) in
  let b = Stringbuilder.write_free(Stringbuilder.make())("") in
  let b = Stringbuilder.write_free(b)("xy") in
  let r = Stringbuilder.to_str(b) in
  let c = Str.get(&r)(1) in
  let m = Str.length(&r) in
  let _ = Str.free(r) in
  n * 1000000 + k * 10000 + m * 1000 + c
    |};

  (* Test 76: to_str ends the builder *)
  run_reject_test ~libs
    ~name: "Reject: builder used after to_str"
    ~code: "E0401" ~line: 5
    {|
open Stdlib

let main: int =
  let b = Stringbuilder.make() in
  let s = Stringbuilder.to_str(b) in
  let b = Stringbuilder.add(b)(65) in
  let _ = Str.free(s) in
  let _ = Stringbuilder.free(b) in
  1
    |};

  (* Test 77: A builder has to end as a string or be freed *)
  run_reject_test ~libs
    ~name: "Reject: builder that is never ended"
    ~code: "E0402" ~line: 5
    {|
open Stdlib

let main: int =
  let b = Stringbuilder.add(Stringbuilder.make())(65) in
  1
    |};

  (* Test 78: Computations of Par. One starts others and waits for their
    values; a value is put after it is waited for, and before, where
    another computation takes it: a linear one; a list goes to another
    computation and is read here too; a computation runs one of its own.
    The abstract machine runs the computations one after the other, the
    oldest first. A let! takes a cell apart, as a pair and by the
    constructor. *)
  run_test ~libs
    ~name: "Par: run, fork, cells, spawn"
    ~expected: 211116
    ~output: "put before\n"
    {|
open Stdlib

let fib(n: int): int = if(n < 2) then n else fib(n - 1) + fib(n - 2)

--- The two calls as two computations, down to a size
let pfib(n: int): Par.t(int) =
  if(n < 3) then Par.return(fib(n))
  else
    do Par {
      let! a = Par.spawn(pfib(n - 1)) in
      let! b = pfib(n - 2) in
      let! x = Par.get(a) in
      return! x + b
    }

let upto(n: int)(tail: list(int)): list(int) =
  if(n == 0) then tail else upto(n - 1)(List.cons(n)(tail))

let sum(xs: list(int))(acc: int): int =
  match xs with
  { List.nil => acc
  ; List.cons(x)(rest) => sum(rest)(acc + x)
  }

--- The list is put by another computation, once this one waits for it
let late(xs: list(int)): Par.t(int) =
  do Par {
    let! (p, f) = Par.cell() in
    let! u = Par.fork(Par.put(p)(xs)) in
    let! ys = Par.get(f) in
    return! sum(ys)(0) + sum(xs)(0)
  }

--- Takes the string, writes it and puts its length
let reader(f: Par.future(string))(q: Par.promise(int)): Par.t(unit) =
  do Par {
    let! s = Par.get(f) in
    let n = Str.length(&s) in
    let _ = Io.print(s) in
    Par.put(q)(n)
  }

--- The string is there before another computation takes it
let early(s: string): Par.t(int) =
  do Par {
    let! (p, f) = Par.cell() in
    let! Tuple.make(q)(g) = Par.cell() in
    let! u = Par.put(p)(s) in
    let! v = Par.fork(reader(f)(q)) in
    Par.get(g)
  }

let main: int =
  let xs = upto(10)(List.nil) in
  Par.run(pfib(8)) * 10000 + Par.run(late(xs)) * 10
  + Par.run(early("put before\n"))
  + Par.run(Par.return(Par.run(pfib(5))))
    |};

  (* Test 79: When no computation can go on and the value of the run is
    not there, the run fails *)
  run_fail_test ~libs
    ~name: "Par: value that is never put"
    ~expected: "a computation waits for a value that is never put"
    {|
open Stdlib

let stuck(n: int): Par.t(int) =
  do Par {
    let! c = Par.cell() in
    let (p, f) = c in
    let! x = Par.get(f) in
    let! u = Par.put(p)(x + n) in
    return! x
  }

let main: int = Par.run(stuck(1))
    |};

  (* Test 80: The value of a cell is taken once. The report is where the
    cell is bound. *)
  run_reject_test ~libs
    ~name: "Reject: value of a cell taken twice"
    ~code: "E0401" ~line: 6
    {|
open Stdlib

let twice(n: int): Par.t(int) =
  do Par {
    let! a = Par.spawn(Par.return(n)) in
    let! x = Par.get(a) in
    let! y = Par.get(a) in
    return! x + y
  }

let main: int = Par.run(twice(20))
    |};

  (* Test 81: A cell gets its value. The report is at the pattern of the
    let!. *)
  run_reject_test ~libs
    ~name: "Reject: cell whose value is never put"
    ~code: "E0402" ~line: 6
    {|
open Stdlib

let lost(n: int): Par.t(int) =
  do Par {
    let! (p, f) = Par.cell() in
    Par.get(f)
  }

let main: int = Par.run(lost(20))
    |};

  (* Test 82: A cell is not an address outside of Par: its words are read
    and written there only *)
  run_reject_test ~libs
    ~name: "Reject: cell read as words"
    ~code: "E0308" ~line: 7
    {|
open Stdlib

let peeked(n: int): Par.t(int) =
  do Par {
    let! a = Par.spawn(Par.return(n)) in
    return! Unsafe.peek(a + 32)
  }

let main: int = Par.run(peeked(20))
    |};

  (* Test 83: A computation gives a string back that it takes with & in a
    let!: the string is linear, and is printed after *)
  run_test ~libs
    ~name: "Par: & in a let!"
    ~expected: 5
    ~output: "lent\n"
    {|
open Stdlib

--- The length of a string and the string, as a computation
let measured(s: string): Par.t(tuple(int)(string)) =
  Par.return(Str.length(s))

let main: int =
  let s = "lent\n" in
  Par.run(do Par {
    let! n = measured(&s) in
    let _ = Io.print(s) in
    return! n
  })
    |};

  (* Test 84: A function of each element of a list and of an array, each
    in a computation of its own, and the results in the order of the
    elements. The function holds a value; lists are elements, and are
    read after; strings, which are linear, are elements and results;
    the array comes back; nothing comes of no element. *)
  run_test ~libs
    ~name: "Par: fanout_list, fanout_array"
    ~expected: 21664444454
    ~output: "Xb\nX\n32112358964321\n"
    {|
open Stdlib

let fib(n: int): int = if(n < 2) then n else fib(n - 1) + fib(n - 2)

let upto(n: int)(tail: list(int)): list(int) =
  if(n == 0) then tail else upto(n - 1)(List.cons(n)(tail))

--- The elements as the digits of a number: their order shows
let digits(xs: list(int))(acc: int): int =
  match xs with
  { List.nil => acc
  ; List.cons(x)(rest) => digits(rest)(acc * 10 + x)
  }

--- Lists of n, n - 1, .. 1 elements
let lists(n: int): list(list(int)) =
  if(n == 0) then List.nil
  else List.cons(upto(n)(List.nil))(lists(n - 1))

let lengths(xss: list(list(int)))(acc: int): int =
  match xss with
  { List.nil => acc
  ; List.cons(xs)(rest) => lengths(rest)(acc * 10 + List.length(xs))
  }

let words(u: unit): list(string) =
  List.cons("ab\n")(List.cons("c\n")(List.nil))

let size(s: string): int =
  let n = Str.length(&s) in
  let _ = Str.free(s) in
  n

let print_all(xs: list(string)): unit =
  match xs with
  { List.nil => ()
  ; List.cons(s)(rest) =>
      let _ = Io.print(s) in
      print_all(rest)
  }

let of_lists(xss: list(list(int)))(k: int): Par.t(int) =
  do Par {
    let! fibs = Par.fanout_list(fib)(upto(6)(List.nil)) in
    let! sums =
      Par.fanout_list(fun(xs: list(int)) => List.sum(xs) + k)(xss) in
    let! none = Par.fanout_list(fib)(List.nil) in
    let! sizes = Par.fanout_list(size)(words(())) in
    let! marked =
      Par.fanout_list(fun(s: string) => Str.set(s)(0)(88))(words(())) in
    let _ = print_all(marked) in
    return! digits(fibs)(0) * 1000000 + digits(sums)(0) * 1000
      + lengths(xss)(0) + List.length(none)
      + digits(sizes)(0) * 1000000000000
  }

let of_arrays(n: int): Par.t(int) =
  do Par {
    let arr = Array.make_with(n)(fun(i: int) => i + 1) in
    let! squares = Par.fanout_array(fun(x: int) => x * x)(&arr) in
    let a = Array.foldl_free
      (fun(x: int)(acc: int) => acc * 3 + x)(0)(squares) in
    let b = Array.foldl_free(fun(x: int)(acc: int) => acc * 10 + x)(0)(arr) in
    let rows = Array.make_with(3)(fun(i: int) => upto(i + 2)(List.nil)) in
    let! turned =
      Par.fanout_array(fun(xs: list(int)) => List.reverse(xs))(&rows) in
    let c = Array.foldl_free
      (fun(xs: list(int))(acc: int) => digits(xs)(acc))(0)(turned) in
    let d = Array.foldl_free
      (fun(xs: list(int))(acc: int) => acc + List.length(xs))(0)(rows) in
    let empty = Array.make(0)(0) in
    let! nothing = Par.fanout_array(fib)(&empty) in
    let e = Array.length(&nothing) in
    let _ = Array.free(nothing) in
    let _ = Array.free(empty) in
    return! a * 1000000 + b + c * 100 + d + e
  }

let main: int =
  let xss = lists(3) in
  let k = List.length(xss) in
  let _ = Io.print(Int.to_str(Par.run(of_lists(xss)(k)))) in
  let _ = Io.print("\n") in
  Par.run(of_arrays(5))
    |};

  (* Test 85: Streams. One is made step by step from a state, also from
    a linear one, a string that ends with the stream; map, the two
    folds in their orders, append, cons, single, length, and lists to
    and from streams, where no element gives no stream. The
    accumulator of a fold is linear here: a builder. *)
  run_test ~libs
    ~name: "Stream: unfold, map, foldl, foldr, append, lists"
    ~expected: 781238554567
    ~output: "STREAM\n2345654321\n"
    {|
open Stdlib

--- n, n + 1, .. last
let count(n: int)(last: int): Stream.t(int) =
  Stream.unfold(fun(i: int) =>
    Tuple.make(i)(if(i < last) then Option.some(i + 1) else Option.none))
    (n)

--- The elements as the digits of a number: their order shows
let digits(s: Stream.t(int)): int =
  Stream.foldl(fun(x: int)(acc: int) => acc * 10 + x)(0)(s)

--- The bytes of a string, which is freed at the last one
let bytes(s: string): Stream.t(int) =
  Stream.unfold(fun(st: tuple(int)(string)) =>
    let (i, s) = st in
    let n = Str.length(&s) in
    let c = Str.get(&s)(i) in
    if(i + 1 < n) then
      Tuple.make(c)(Option.some(Tuple.make(i + 1)(s)))
    else
      let _ = Str.free(s) in
      Tuple.make(c)(Option.none))(Tuple.make(0)(s))

let main: int =
  let a = digits(Stream.map(fun(x: int) => x + 1)(count(1)(5))) in
  let b =
    Stream.foldr(fun(x: int)(acc: int) => acc * 10 + x)(0)(count(1)(5)) in
  let c =
    digits(Stream.append(count(7)(8))(Stream.cons(1)(Stream.single(2)))) in
  let d = Stream.length(count(3)(40)) in
  let e = List.sum(Stream.to_list(count(1)(10))) in
  let f =
    match Stream.of_list(Stream.to_list(count(4)(6))) with
    { Option.none => 0
    ; Option.some(s) => digits(s)
    } in
  let g =
    match Stream.of_list(List.nil{int}) with
    { Option.none => 7
    ; Option.some(s) => digits(s)
    } in
  let out = Stream.foldl(fun(c: int)(b: Stringbuilder.t) =>
    Stringbuilder.add(b)(c - 32))(Stringbuilder.make())(bytes("stream")) in
  let _ = Io.print(Stringbuilder.to_str(Stringbuilder.add(out)(10))) in
  let _ = Io.print(Int.to_str(a * 100000 + b)) in
  let _ = Io.print("\n") in
  ((c * 100 + d) * 100 + e) * 10000 + f * 10 + g
    |};

  (* Test 86: A stream is read once *)
  run_reject_test ~libs
    ~name: "Reject: stream read twice"
    ~code: "E0401" ~line: 4
    {|
open Stdlib

let twice(s: Stream.t(int)): int =
  Stream.length(s) + Stream.length(s)

let main: int = twice(Stream.single(1))
    |};

  (* Test 87: A stream has to be read *)
  run_reject_test ~libs
    ~name: "Reject: stream that is never read"
    ~code: "E0402" ~line: 4
    {|
open Stdlib

let lost(s: Stream.t(int)): int = 1

let main: int = lost(Stream.single(1))
    |};

  (* Test 88: The lines of a file as a stream of strings: with and
    without a line end after the last one, lines of no bytes, and no
    stream for a file of no bytes and for no file *)
  run_test ~libs
    ~name: "Io: lines"
    ~expected: 23929
    ~output: "[one][two]\n[one][][two]\n\n[][]\n\n"
    ~files: [("a.txt", "one\ntwo\n"); ("b.txt", "one\n\ntwo"); ("c.txt", "");
             ("d.txt", "\n\n")]
    {|
open Stdlib

let written(name: string)(text: string): unit =
  Io.close(Io.write(Io.create(name))(text))

--- The line is printed between brackets
let shown(line: string): int =
  let b = Stringbuilder.add(Stringbuilder.make())(91) in
  let b = Stringbuilder.write_free(b)(line) in
  let _ = Io.print(Stringbuilder.to_str(Stringbuilder.add(b)(93))) in
  1

--- The number of lines, or 9 if there is no stream
let lines(name: string): int =
  let n =
    match Io.lines(name) with
    { Option.none => 9
    ; Option.some(s) => Stream.sum_by(shown)(s)
    } in
  let _ = Io.print("\n") in
  n

let main: int =
  let _ = written("a.txt")("one\ntwo\n") in
  let _ = written("b.txt")("one\n\ntwo") in
  let _ = written("c.txt")("") in
  let _ = written("d.txt")("\n\n") in
  let a = lines("a.txt") in
  let b = lines("b.txt") in
  let c = lines("c.txt") in
  let d = lines("d.txt") in
  let e = lines("none.txt") in
  (((a * 10 + b) * 10 + c) * 10 + d) * 10 + e
    |};

  (* Test 89: A function of each element of a stream, each in a
    computation of its own, and the results in the order of the
    elements: ints, one element with a function that holds a value,
    strings to strings, and the lines of a file *)
  run_test ~libs
    ~name: "Par: fanout_stream"
    ~expected: 1123587535
    ~output: "Xb\nX\n"
    ~files: [("w.txt", "one\nthree\n")]
    {|
open Stdlib

let fib(n: int): int = if(n < 2) then n else fib(n - 1) + fib(n - 2)

--- n, n + 1, .. last
let count(n: int)(last: int): Stream.t(int) =
  Stream.unfold(fun(i: int) =>
    Tuple.make(i)(if(i < last) then Option.some(i + 1) else Option.none))
    (n)

let digits(s: Stream.t(int)): int =
  Stream.foldl(fun(x: int)(acc: int) => acc * 10 + x)(0)(s)

let size(s: string): int =
  let n = Str.length(&s) in
  let _ = Str.free(s) in
  n

let printed(s: string): int =
  let n = Str.length(&s) in
  let _ = Io.print(s) in
  n

let main: int =
  let a = digits(Par.run(Par.fanout_stream(fib)(count(1)(6)))) in
  let k = Stream.length(count(1)(3)) in
  let b = Stream.sum(Par.run(
    Par.fanout_stream(fun(x: int) => x + k)(Stream.single(4)))) in
  let words = Stream.cons("ab\n")(Stream.single("c\n")) in
  let marked = Par.run(
    Par.fanout_stream(fun(s: string) => Str.set(s)(0)(88))(words)) in
  let c = Stream.sum_by(printed)(marked) in
  let _ = Io.close(Io.write(Io.create("w.txt"))("one\nthree\n")) in
  let d =
    match Io.lines("w.txt") with
    { Option.none => 0
    ; Option.some(lines) => digits(Par.run(Par.fanout_stream(size)(lines)))
    } in
  ((a * 10 + b) * 10 + c) * 100 + d
    |};

  (* Test 90: (t, u) is Tuple.make(t)(u): from a function with type
    parameters, from either branch, in a pair, with a linear part, and
    in a constructor. A constructor make of the program's own is not
    taken for it. *)
  run_test ~libs
    ~name: "(t, u): a pair of the library"
    ~expected: 215615556
    {|
open Stdlib

data box: type where
  { make: int -> box
  }

let unboxed(b: box): int =
  match b with
  { make(n) => n
  }

let swap{a}{b}(xy: tuple(a)(b)): tuple(b)(a) =
  let (x, y) = xy in (y, x)

let fib(n: int): tuple(int)(int) =
  if(n == 0) then (0, 1)
  else
    let (a, b) = fib(n / 2) in
    let c = a * (b * 2 - a) in
    let d = a * a + b * b in
    if(n % 2 == 0) then (c, d) else (d, c + d)

let nested(n: int): tuple(tuple(int)(int))(int) = ((n, n + 1), n * (2 + 1))

let swapped(u: unit): int =
  let (a, b) = swap((1, 2)) in
  a * 10 + b

let fibs(u: unit): int =
  let (f, g) = fib(30) in
  (f - 832040) + (g - 1346269)

let parts(u: unit): int =
  let (xy, z) = (nested(5), 0) in
  let (pq, y) = xy in
  let (p, q) = pq in
  (p * 10 + q) * 100 + y + z

let linear(s: string): int =
  let n = Str.length(&s) in
  let (m, s) = (n + 1, s) in
  let _ = Str.free(s) in
  m

let main: int =
  let o = Option.some((7, 8)) in
  let k = match o with
    { Option.none => 0
    ; Option.some(pair) => let (u, v) = pair in u * v
    } in
  ((swapped(()) * 10000 + parts(())) * 10 + linear("four")) * 100 + k
  + fibs(()) + unboxed(make(0))
    |};

  (* Test 91: Twelve strings as the arguments of one call are more
    values than registers hold. They go around five times, and each is
    freed. *)
  run_test ~libs
    ~name: "More values than registers: twelve strings"
    ~expected: 330
    {|
open Stdlib

let weigh(s: string)(k: int): int =
  let n = Str.length(&s) in
  let _ = Str.free(s) in
  n * k

let turn(n: int)(s1: string)(s2: string)(s3: string)(s4: string)
    (s5: string)(s6: string)(s7: string)(s8: string)(s9: string)
    (s10: string)(s11: string)(s12: string): int =
  if(n == 0) then
    weigh(s1)(1) + weigh(s2)(2) + weigh(s3)(3) + weigh(s4)(4)
    + weigh(s5)(5) + weigh(s6)(6) + weigh(s7)(7) + weigh(s8)(8)
    + weigh(s9)(9) + weigh(s10)(10) + weigh(s11)(11) + weigh(s12)(12)
  else
    turn(n - 1)(s2)(s3)(s4)(s5)(s6)(s7)(s8)(s9)(s10)(s11)(s12)(s1)

let main: int =
  turn(5)("one")("two")("three")("four")("five")("six")("seven")("eight")
    ("nine")("ten")("eleven")("twelve")
    |};

  (* Test 92: Jobs with more values than registers hold: each job has
    words of its own for them *)
  run_test ~libs
    ~name: "More values than registers: in the jobs of Par"
    ~expected: 5468
    {|
open Stdlib

let spin(n: int)(a1: int)(a2: int)(a3: int)(a4: int)(a5: int)(a6: int)
    (a7: int)(a8: int)(a9: int)(a10: int)(a11: int)(a12: int)(a13: int)
    (a14: int): int =
  if(n == 0) then
    a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8
    + 9 * a9 + 10 * a10 + 11 * a11 + 12 * a12 + 13 * a13 + 14 * a14
  else
    spin(n - 1)(a2)(a3)(a4)(a5)(a6)(a7)(a8)(a9)(a10)(a11)(a12)(a13)(a14)
      (a1 + n)

let upto(n: int)(acc: list(int)): list(int) =
  if(n == 0) then acc else upto(n - 1)(List.cons(n)(acc))

let main: int =
  List.sum(Par.run(Par.fanout_list(
    fun(x: int) => spin(x)(x)(2)(3)(4)(5)(6)(7)(8)(9)(10)(11)(12)(13)(14))
    (upto(6)(List.nil))))
    |};

  (* Test 93: A pipe into functions of the library; &s |> f lends s as
    f(&s) does *)
  run_test ~libs
    ~name: "t |> f: with the library, and a lent argument"
    ~expected: 514
    {|
open Stdlib

let main: int =
  let s = "hello" in
  let n = &s |> Str.length in
  let _ = s |> Str.free in
  let total =
    List.cons(1)(List.cons(2)(List.cons(3)(List.nil)))
    |> List.map(fun(x: int) => x * x)
    |> List.sum in
  n * 100 + total
    |};

  print_summary ()
