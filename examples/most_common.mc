open Stdlib

--- The three most common numbers of a file, multiplied. The file has one
--- number on each line, and the program is run with its name. Of numbers
--- that are as common as each other the larger ones are taken.

module Counts = Dict(Int)

--- All that the file of that name holds
let contents(name: string): string =
  match Io.existing(name) with
  { Option.none => Unsafe.abort(4)
  ; Option.some(f) =>
      let text = Io.read(&f) in
      let _ = Io.close(f) in
      text
  }

let counted(counts: Counts.t(int))(x: int): Counts.t(int) =
  let seen = Counts.find(&counts)(x) in
  Counts.add(counts)(x)(Option.get_or(0)(seen) + 1)

--- Counts the numbers from byte i on: digits, with other bytes between
--- them. x is what the digits just before i make, if there are any.
let numbers(text: string)(n: int)(i: int)(x: int)(any: bool)
    (counts: Counts.t(int)): tuple(Counts.t(int))(string) =
  if(i == n) then
    Tuple.mk_tuple(if(any) then counted(counts)(x) else counts)(text)
  else
    let c = Str.get(&text)(i) in
    if(47 < c && c < 58) then
      numbers(text)(n)(i + 1)(x * 10 + c - 48)(true)(counts)
    else
      numbers(text)(n)(i + 1)(0)(false)(
        if(any) then counted(counts)(x) else counts)

--- Takes the most common number out: 1 if there is none
let most_common(counts: Counts.t(int)): tuple(int)(Counts.t(int)) =
  let best = Counts.fold(fun(x: int)(times: int)(best: tuple(int)(int)) =>
      if(Tuple.second(best) < times) then Tuple.mk_tuple(x)(times) else best
    )(Tuple.mk_tuple(1)(0))(&counts) in
  let x = Tuple.first(best) in
  Tuple.mk_tuple(x)(Counts.remove(counts)(x))

let main(): int =
  let text = contents(Io.argv_str(1)) in
  let n = Str.length(&text) in
  let (counts, text) = numbers(text)(n)(0)(0)(false)(Counts.make()) in
  let _ = Str.free(text) in
  let a = most_common(&counts) in
  let b = most_common(&counts) in
  let c = most_common(&counts) in
  let _ = Counts.free(counts) in
  a * b * c
