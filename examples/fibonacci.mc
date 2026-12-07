code pair: type -> type -> type where
  { fst: {a}{b} pair(a)(b) -> a
  ; snd: {a}{b} pair(a)(b) -> b
  }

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
  fst{int}{int}(fib(Stdlib.Io.argv_int(1)))