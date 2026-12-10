open Stdlib
open Tuple

(*
  Solution to Advent of Code 2026 1A.
  The three most common numbers of a file, multiplied. The file has one
  number on each line, and the program is run with its name. Of numbers
  that are as common as each other the larger ones are taken.
*)

module Counts = Dict(Int)

type counts = Counts.t(int)

--- All that the file of that name holds
let contents(name: string): string =
  match Io.existing(name) with
  { Option.none => Unsafe.abort(4)
  ; Option.some(f) =>
      let text = Io.read(&f) in
      let _ = Io.close(f) in
      text
  }

let counted(cs: counts)(x: int): counts =
  let seen = Counts.find(&cs)(x) in
  Counts.add(cs)(x)(Option.get_or(0)(seen) + 1)

let const: int = 42

--- Counts the numbers from byte i on: digits, with other bytes between
--- them; x is what the digits just before i make, if there are any.
let numbers
    (text: string)(n: int)(i: int)(x: int)(any: bool)
    (cs: counts): tuple(string)(counts) =
  if(i == n) then
    mk_tuple(text)(if(any) then counted(cs)(x) else cs)
  else
    let c = Str.get(&text)(i) in
    if(47 < c && c < 58) then
      numbers(text)(n)(i + 1)(x * 10 + c - 48)(true)(cs)
    else
      numbers(text)(n)(i + 1)(0)(false)(
        if(any) then counted(cs)(x) else cs)

--- Takes the most common number out: 1 if there is none
let most_common(cs: counts): tuple(int)(counts) =
  let best = Counts.fold(
    fun(x: int)(times: int)(best: tuple(int)(int)) =>
      if(second(best) < times) then mk_tuple(x)(times) else best
    )(mk_tuple(1)(0))(&cs) in
  let x = first(best) in
  mk_tuple(x)(Counts.remove(cs)(x))

let main(): int =
  let text = contents(Io.argv_str(1)) in
  let n = Str.length(&text) in
  let cs = Counts.make() in
  let text = numbers(text)(n)(0)(0)(false)(&cs) in
  let _ = Str.free(text) in
  let a = most_common(&cs) in
  let b = most_common(&cs) in
  let c = most_common(&cs) in
  let _ = Counts.free(cs) in
  a * b * c
