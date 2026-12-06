--- Strings: a number of bytes at one address, read and written in place.
--- A string is linear: every operation gives it back, and free ends it.
--- borrow lends it to a function, which reads it through views. A view is
--- not linear, and it is gone when the function is done: all that comes
--- back is an int, in which no view can hide.
--- The program aborts with code 1 at a byte that is out of bounds, and
--- with code 2 at a negative number of bytes.
module Str: sig
  type lin t
  --- Some of the bytes of a string, while it is borrowed
  type view

  --- n bytes, all the low byte of v
  let make(n: int)(v: int): t
  let length(s: t): Tuple.tuple(int)(t)
  --- For 0 <= i < length: the byte, from 0 to 255
  let get(s: t)(i: int): Tuple.tuple(int)(t)
  --- The low byte of v
  let set(s: t)(i: int)(v: int): t
  let free(s: t): unit
  --- -1 if s1 is before s2 byte by byte, as a beginning of it is, 1 if it
  --- is after it, and 0 if they are the same
  let cmp(s1: t)(s2: t): Tuple.tuple(int)(Tuple.tuple(t)(t))
  --- What f makes of a view of all bytes
  let borrow(s: t)(f: view -> int): Tuple.tuple(int)(t)

  let size(v: view): int
  --- For 0 <= i < size: the byte, from 0 to 255
  let at(v: view)(i: int): int
  --- The n bytes from byte i on, for 0 <= i and i + n <= size
  let part(v: view)(i: int)(n: int): view
  --- A new string of the bytes
  let copy(v: view): t
end = struct
  --- The address of a word with the number of bytes, which follow it. The
  --- byte after the last one is 0, as C wants it.
  type t = int

  --- The address of four words: the address of the first byte, the number
  --- of bytes, the next view of the same borrow, and its first view
  type view = int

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

  --- The view of all bytes, with which a borrow begins
  let first_view(s: int): int =
    let d = Unsafe.words(4) in
    let _ = Unsafe.poke(d)(s + 8) in
    let _ = Unsafe.poke(d + 8)(Unsafe.peek(s)) in
    let _ = Unsafe.poke(d + 24)(d) in
    d

  --- Gives back the view and those after it
  let release_from(d: int): int =
    if(d == 0) then 0
    else
      let next = Unsafe.peek(d + 16) in
      let _ = Unsafe.release(d) in
      release_from(next)

  let borrow(s: t)(f: view -> int): Tuple.tuple(int)(t) =
    let d = first_view(s) in
    let x = f(d) in
    let _ = release_from(d) in
    Tuple.mk_tuple{int}{t}(x)(s)

  let size(v: view): int = Unsafe.peek(v + 8)

  let at(v: view)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(v + 8)) then Unsafe.peek8(Unsafe.peek(v) + i)
    else Unsafe.abort(1)

  --- The new view goes between the first view of the borrow and its next
  let part(v: view)(i: int)(n: int): view =
    let m = Unsafe.peek(v + 8) in
    if(n < 0) then Unsafe.abort(2)
    else if(i < 0) then Unsafe.abort(1)
    else if(m < i) then Unsafe.abort(1)
    else if(m - i < n) then Unsafe.abort(1)
    else
      let first = Unsafe.peek(v + 24) in
      let d = Unsafe.words(4) in
      let _ = Unsafe.poke(d)(Unsafe.peek(v) + i) in
      let _ = Unsafe.poke(d + 8)(n) in
      let _ = Unsafe.poke(d + 16)(Unsafe.peek(first + 16)) in
      let _ = Unsafe.poke(d + 24)(first) in
      let _ = Unsafe.poke(first + 16)(d) in
      d

  let copy_from(s: int)(p: int)(i: int): int =
    if(i == Unsafe.peek(s)) then s
    else
      let _ = Unsafe.poke8(s + 8 + i)(Unsafe.peek8(p + i)) in
      copy_from(s)(p)(i + 1)

  let copy(v: view): t =
    copy_from(room(Unsafe.peek(v + 8)))(Unsafe.peek(v))(0)
end
