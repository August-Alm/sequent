open Stdlib
open Pair

let fib_aux(fs: IntArray.t)(n: int): IntArray.t =
  if(n == 0) then
    let fs = IntArray.set(fs)(0)(0) in
    let fs = IntArray.set(fs)(1)(1) in
    fs
  else
    let fs = fib_aux(fs)(n / 2) in
    let a = IntArray.get(&fs)(0) in
    let b = IntArray.get(&fs)(1) in
    let c = a * (b * 2 - a) in
    let d = a * a + b * b in
    if(n % 2 == 0) then
      let fs = IntArray.set(fs)(0)(c) in
      let fs = IntArray.set(fs)(1)(d) in
      fs
    else
      let fs = IntArray.set(fs)(0)(d) in
      let fs = IntArray.set(fs)(1)(c + d) in
      fs

let fibonacci(n: int): int =
  let fs = IntArray.make(2)(0) in
  let fs = fib_aux(fs)(n) in
  let a = IntArray.get(&fs)(0) in
  let _ = IntArray.free(fs) in
  a

let fib(n: int): pair(int)(int) =
  if(n == 0) then
    new pair(int)(int) { fst => 0; snd => 1 }
  else
    let ab = fib(n / 2) in
    let a = fst{int}{int}(ab) in
    let b = snd{int}{int}(ab) in
    let c = a * (b * 2 - a) in
    let d = a * a + b * b in
    if(n % 2 == 0) then
      new pair(int)(int) { fst => c; snd => d }
    else
      new pair(int)(int) { fst => d; snd => c + d }

--- The n:th Fibonacci, for the n that the program is run with. Needs the
--- library: compile mc/stdlib.mc with this file.
let main(): int =
  fibonacci(Stdlib.Io.argv_int(1))
  --- fst{int}{int}(fib(Stdlib.Io.argv_int(1)))