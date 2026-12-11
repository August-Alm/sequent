open Stdlib

(*
  How many words of a text match a pattern? In the pattern, * stands for
  any bytes and ? for any one byte. The program is run with the pattern
  and the text:

    wildcard 'b*an?' 'banana bandana cabana band'

  prints 3. Both strings are lent for one lifetime and only read, in many
  places at once. Every read takes the key of that lifetime. Here a read
  is a step of Bo, which passes the key on unseen, and a question about
  the strings is a value: first and exists take one.
*)

--- A string that is lent for the lifetime l, to be read.
type text(l: lifetime) = LentStr.share(l)

let size{l: lifetime}(v: text(l)): bo(l)(int) =
  Bo.lift(fun(n: Life.now(l)) =o Bytes.size(n)(v))

let at{l: lifetime}(v: text(l))(i: int): bo(l)(int) =
  Bo.lift(fun(n: Life.now(l)) =o Bytes.at(n)(v)(i))

--- The first i from lo up to hi for which it holds, or hi if there is none
let first{l: lifetime}
    (lo: int)(hi: int)(holds: int -> bo(l)(bool)): bo(l)(int) =
  do Bo {
    if(lo == hi) then return! hi
    else
      let! found = holds(lo) in
      if(found) then return! lo else first(lo + 1)(hi)(holds)
  }

let exists{l: lifetime}
    (lo: int)(hi: int)(holds: int -> bo(l)(bool)): bo(l)(bool) =
  do Bo {
    let! i = first(lo)(hi)(holds) in
    return! i < hi
  }

let star: int = 42
let any_one: int = 63
let blank: int = 32

let space{l: lifetime}(t: text(l))(i: int): bo(l)(bool) =
  do Bo {
    let! c = at(t)(i) in
    return! c == blank
  }

--- Does the pattern from its byte i on match the bytes of the text from j
--- up to stop?
let matches{l: lifetime}
    (pattern: text(l))(i: int)(t: text(l))(stop: int)(j: int): bo(l)(bool) =
  do Bo {
    let! m = size(pattern) in
    if(i == m) then return! j == stop
    else
      let! c = at(pattern)(i) in
      if(c == star) then
        --- The star is the bytes from j up to k, for some k.
        exists(j)(stop + 1)(matches(pattern)(i + 1)(t)(stop))
      else if(j == stop) then return! false
      else
        let! d = at(t)(j) in
        if(c == any_one || c == d) then
          matches(pattern)(i + 1)(t)(stop)(j + 1)
        else
          return! false
  }

--- The words from byte i of the text on that match the pattern, counted.
--- A word is the bytes between two blanks, if there are any.
let matching{l: lifetime}
    (pattern: text(l))(t: text(l))(i: int): bo(l)(int) =
  do Bo {
    let! n = size(t) in
    if(n < i) then return! 0
    else
      let! stop = first(i)(n)(space(t)) in
      let! here = matches(pattern)(0)(t)(stop)(i) in
      let! later = matching(pattern)(t)(stop + 1) in
      return! (if(i < stop && here) then 1 else 0) + later
  }

let main(): int =
  let pattern = Io.argv_str(1) in
  let words = Io.argv_str(2) in
  let Life.begun(n) = Life.start() in
  let (p, lent_pattern) = LentStr.lend(pattern) in
  let (t, lent_words) = LentStr.lend(words) in
  let found = Bo.run(&n)(matching(p)(t)(0)) in
  let over = Life.finish(n) in
  let _ = Str.free(Borrow.reclaim(lent_pattern)(over)) in
  let _ = Str.free(Borrow.reclaim(lent_words)(over)) in
  found
