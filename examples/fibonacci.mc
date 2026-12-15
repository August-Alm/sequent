open Stdlib
open Tuple

let fib(n: int): tuple(int)(int) =
  if(n == 0) then
    mk_tuple(0)(1)
  else
    let (a, b) = fib(n / 2) in
    let c = a * (b * 2 - a) in
    let d = a * a + b * b in
    if(n % 2 == 0) then
      mk_tuple(c)(d)
    else
      mk_tuple(d)(c + d)

--- The n:th Fibonacci, for the n that the program is run with. Needs the
--- library: compile mc/stdlib.mc with this file.
let main(): int =
  first{int}{int}(fib(Stdlib.Io.argv_int(1)))