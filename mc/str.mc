--- Strings: a number of bytes at one address, read and written in place.
--- A string is linear: every operation gives it back, and free ends it.
--- To be read in several places it is lent: LentStr and Bytes.
--- The program aborts with code 1 at a byte that is out of bounds, and
--- with code 2 at a negative number of bytes.
module Str: sig
  type lin t

  --- n bytes, all the low byte of v
  val make(n: int)(v: int): t
  val length(s: t): Tuple.tuple(int)(t)
  --- For 0 <= i < length: the byte, from 0 to 255
  val get(s: t)(i: int): Tuple.tuple(int)(t)
  --- The low byte of v
  val set(s: t)(i: int)(v: int): t
  val free(s: t): unit
  --- -1 if s1 is before s2 byte by byte, as a beginning of it is, 1 if it
  --- is after it, and 0 if they are the same
  val cmp(s1: t)(s2: t): Tuple.tuple(int)(Tuple.tuple(t)(t))
end = struct
  --- The address of a word with the number of bytes, which follow it. The
  --- byte after the last one is 0, as C wants it.
  type t = int

  let poke_from(s: int)(i: int)(v: int): int =
    if(i == Unsafe.peek(s)) then s
    else
      let _ = Unsafe.poke8(s + 8 + i)(v) in
      poke_from(s)(i + 1)(v)

  --- The words of the number, of n bytes, and of the 0 after them
  let room(n: int): int =
    if(n < 0) then Unsafe.abort(2)
    else
      let s = Unsafe.words(1 + (n + 8) / 8) in
      let _ = Unsafe.poke(s)(n) in
      s

  let make(n: int)(v: int): t = poke_from(room(n))(0)(v)

  let length(s: t): Tuple.tuple(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek(s))(s)

  --- The address of byte i
  let byte(s: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(s)) then s + 8 + i
    else Unsafe.abort(1)

  let get(s: t)(i: int): Tuple.tuple(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek8(byte(s)(i)))(s)

  let set(s: t)(i: int)(v: int): t =
    let _ = Unsafe.poke8(byte(s)(i))(v) in
    s

  let free(s: t): unit =
    let _ = Unsafe.release(s) in
    ()

  let extern memcmp(a: int)(b: int)(n: int): int = "memcmp"

  --- -1, 0 or 1 for an int of C: what is above its 32 bits is not read
  let sign(r: int): int =
    let w = r % 4294967296 in
    if(w == 0) then 0
    else if(2147483647 < w || (0 - 2147483649 < w && w < 0)) then 0 - 1
    else 1

  let cmp(s1: t)(s2: t): Tuple.tuple(int)(Tuple.tuple(t)(t)) =
    let n1 = Unsafe.peek(s1) in
    let n2 = Unsafe.peek(s2) in
    let c = sign(memcmp(s1 + 8)(s2 + 8)(if(n1 < n2) then n1 else n2)) in
    let c =
      if(c == 0 && n1 < n2) then 0 - 1
      else if(c == 0 && n2 < n1) then 1
      else c in
    Tuple.mk_tuple{int}{Tuple.tuple(t)(t)}(c)(Tuple.mk_tuple{t}{t}(s1)(s2))
end
