--- String builders: bytes are written one after the other, with room made
--- for them as needed, and are a string in the end.
--- A builder is linear: every operation gives it back, and to_str or free
--- ends it.
--- This module is unsafe: it reads and makes a string the way Str lays it
--- out, which nothing here says. Needs Tuple and Str.
module Stringbuilder: sig
  type lin t

  --- With no bytes yet
  val make(): t
  --- The number of bytes so far
  val length(b: t): Tuple.t(int)(t)
  --- One more byte: the low byte of c
  val add(b: t)(c: int): t
  --- The bytes of s after those so far. The string comes back:
  --- let b = Stringbuilder.write(b)(&s) in
  val write(b: t)(s: Str.t): Tuple.t(t)(Str.t)
  --- The same, and the string is gone then
  val write_free(b: t)(s: Str.t): t
  --- The bytes as a string, which is not copied; the builder is gone then
  val to_str(b: t): Str.t
  val free(b: t): unit
end = struct
  --- The address of three words: the address of the next byte, the
  --- address after the last byte there is room for, and the address of
  --- the string that the bytes are in. The string has its length only in
  --- the end.
  type t = int

  --- The bytes do not overlap here
  let extern move(to: int)(from: int)(bytes: int): int = "memmove"

  --- A string without bytes, with room for n and for the 0 after them:
  --- new words are 0
  let room(n: int): int = Unsafe.words(1 + (n + 8) / 8)

  let make(): t =
    let b = Unsafe.words(3) in
    let s = room(15) in
    let _ = Unsafe.poke(b)(s + 8) in
    let _ = Unsafe.poke(b + 8)(s + 8 + 15) in
    let _ = Unsafe.poke(b + 16)(s) in
    b

  let length(b: t): Tuple.t(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek(b) - Unsafe.peek(b + 16) - 8)(b)

  --- With room for n bytes more, and for more than twice what there was:
  --- the bytes move to a new string
  let grown(b: int)(n: int): int =
    let s = Unsafe.peek(b + 16) in
    let k = Unsafe.peek(b) - s - 8 in
    let had = Unsafe.peek(b + 8) - s - 8 in
    let more = if(k + n < 2 * had + 1) then 2 * had + 1 else k + n in
    let u = room(more) in
    let _ = move(u + 8)(s + 8)(k) in
    let _ = Unsafe.release(s) in
    let _ = Unsafe.poke(b)(u + 8 + k) in
    let _ = Unsafe.poke(b + 8)(u + 8 + more) in
    let _ = Unsafe.poke(b + 16)(u) in
    b

  --- c after the bytes so far, in more room if there is none for it
  let add_grown(b: int)(c: int): int =
    let p = Unsafe.peek(b) in
    if(p < Unsafe.peek(b + 8)) then
      let _ = Unsafe.poke8(p)(c) in
      let _ = Unsafe.poke(b)(p + 1) in
      b
    else add_grown(grown(b)(1))(c)

  --- The same, small enough to be copied to where it is used: only a
  --- builder without room goes on to add_grown
  let add(b: t)(c: int): t =
    let p = Unsafe.peek(b) in
    if(p < Unsafe.peek(b + 8)) then
      let _ = Unsafe.poke8(p)(c) in
      let _ = Unsafe.poke(b)(p + 1) in
      b
    else add_grown(b)(c)

  let write(b: t)(s: Str.t): Tuple.t(t)(Str.t) =
    let from = Unsafe.cast{int}(s) in
    let n = Unsafe.peek(from) in
    let b =
      if(Unsafe.peek(b + 8) - Unsafe.peek(b) < n) then grown(b)(n) else b in
    let p = Unsafe.peek(b) in
    let _ = move(p)(from + 8)(n) in
    let _ = Unsafe.poke(b)(p + n) in
    Tuple.mk_tuple{t}{Str.t}(b)(Unsafe.cast{Str.t}(from))

  let write_free(b: t)(s: Str.t): t =
    let (b, s) = write(b)(s) in
    let _ = Str.free(s) in
    b

  let to_str(b: t): Str.t =
    let s = Unsafe.peek(b + 16) in
    let _ = Unsafe.poke(s)(Unsafe.peek(b) - s - 8) in
    let _ = Unsafe.release(b) in
    Unsafe.cast{Str.t}(s)

  let free(b: t): unit =
    let _ = Unsafe.release(Unsafe.peek(b + 16)) in
    let _ = Unsafe.release(b) in
    ()
end
