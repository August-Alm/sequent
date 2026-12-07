--- Reading and writing what is lent out, with the key of its lifetime:
--- let c = Bytes.at(&n)(v)(i) in. The program aborts with code 1 at an
--- index that is out of bounds. Unsafe: a share and a writer are the
--- address of what is lent. Needs the Lent modules of stdlib.mc.

--- The bytes of a lent string
module Bytes: sig
  let size{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))
    : Tuple.tuple(int)(Life.now(l))
  --- For 0 <= i < size: the byte, from 0 to 255
  let at{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))(i: int)
    : Tuple.tuple(int)(Life.now(l))
  --- -1, 0 or 1, as Str.cmp of the two strings
  let cmp{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))
      (w: LentStr.share(l)): Tuple.tuple(int)(Life.now(l))
  --- A new string of the bytes
  let copy{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))
    : Tuple.tuple(Str.t)(Life.now(l))
  --- The low byte of c
  let set{l: Life.lifetime}(n: Life.now(l))(m: LentStr.mut(l))(i: int)
      (c: int): Tuple.tuple(LentStr.mut(l))(Life.now(l))
end = struct
  let extern memcmp(a: int)(b: int)(n: int): int = "memcmp"
  let extern memmove(to: int)(from: int)(bytes: int): int = "memmove"

  --- The address of byte i
  let byte(p: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(p)) then p + 8 + i
    else Unsafe.abort(1)

  let size{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))
      : Tuple.tuple(int)(Life.now(l)) =
    Tuple.mk_tuple{int}{Life.now(l)}(Unsafe.peek(Unsafe.cast{int}(v)))(n)

  let at{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))(i: int)
      : Tuple.tuple(int)(Life.now(l)) =
    let c = Unsafe.peek8(byte(Unsafe.cast{int}(v))(i)) in
    Tuple.mk_tuple{int}{Life.now(l)}(c)(n)

  --- -1, 0 or 1 for an int of C: what is above its 32 bits is not read
  let sign(r: int): int =
    let w = r % 4294967296 in
    if(w == 0) then 0
    else if(2147483647 < w || (0 - 2147483649 < w && w < 0)) then 0 - 1
    else 1

  let cmp{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))
      (w: LentStr.share(l)): Tuple.tuple(int)(Life.now(l)) =
    let p = Unsafe.cast{int}(v) in
    let q = Unsafe.cast{int}(w) in
    let a = Unsafe.peek(p) in
    let b = Unsafe.peek(q) in
    let c = sign(memcmp(p + 8)(q + 8)(if(a < b) then a else b)) in
    let c =
      if(c == 0 && a < b) then 0 - 1
      else if(c == 0 && b < a) then 1
      else c in
    Tuple.mk_tuple{int}{Life.now(l)}(c)(n)

  let copy{l: Life.lifetime}(n: Life.now(l))(v: LentStr.share(l))
      : Tuple.tuple(Str.t)(Life.now(l)) =
    let p = Unsafe.cast{int}(v) in
    let k = Unsafe.peek(p) in
    let s = Unsafe.cast{int}(Str.make(k)(0)) in
    let _ = memmove(s + 8)(p + 8)(k) in
    Tuple.mk_tuple{Str.t}{Life.now(l)}(Unsafe.cast{Str.t}(s))(n)

  let set{l: Life.lifetime}(n: Life.now(l))(m: LentStr.mut(l))(i: int)
      (c: int): Tuple.tuple(LentStr.mut(l))(Life.now(l)) =
    let p = Unsafe.cast{int}(m) in
    let _ = Unsafe.poke8(byte(p)(i))(c) in
    Tuple.mk_tuple{LentStr.mut(l)}{Life.now(l)}(
      Unsafe.cast{LentStr.mut(l)}(p))(n)
end

--- The elements of a lent array of ints
module Ints: sig
  let length{l: Life.lifetime}(n: Life.now(l))(v: LentIntArray.share(l))
    : Tuple.tuple(int)(Life.now(l))
  --- For 0 <= i < length
  let get{l: Life.lifetime}(n: Life.now(l))(v: LentIntArray.share(l))
      (i: int): Tuple.tuple(int)(Life.now(l))
  let set{l: Life.lifetime}(n: Life.now(l))(m: LentIntArray.mut(l))(i: int)
      (x: int): Tuple.tuple(LentIntArray.mut(l))(Life.now(l))
end = struct
  --- The address of element i
  let element(p: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(p)) then Unsafe.slot(p)(i)
    else Unsafe.abort(1)

  let length{l: Life.lifetime}(n: Life.now(l))(v: LentIntArray.share(l))
      : Tuple.tuple(int)(Life.now(l)) =
    Tuple.mk_tuple{int}{Life.now(l)}(Unsafe.peek(Unsafe.cast{int}(v)))(n)

  let get{l: Life.lifetime}(n: Life.now(l))(v: LentIntArray.share(l))
      (i: int): Tuple.tuple(int)(Life.now(l)) =
    let x = Unsafe.peek(element(Unsafe.cast{int}(v))(i)) in
    Tuple.mk_tuple{int}{Life.now(l)}(x)(n)

  let set{l: Life.lifetime}(n: Life.now(l))(m: LentIntArray.mut(l))(i: int)
      (x: int): Tuple.tuple(LentIntArray.mut(l))(Life.now(l)) =
    let p = Unsafe.cast{int}(m) in
    let _ = Unsafe.poke(element(p)(i))(x) in
    Tuple.mk_tuple{LentIntArray.mut(l)}{Life.now(l)}(
      Unsafe.cast{LentIntArray.mut(l)}(p))(n)
end

--- The elements of a lent array of floats
module Floats: sig
  let length{l: Life.lifetime}(n: Life.now(l))(v: LentFloatArray.share(l))
    : Tuple.tuple(int)(Life.now(l))
  --- For 0 <= i < length
  let get{l: Life.lifetime}(n: Life.now(l))(v: LentFloatArray.share(l))
      (i: int): Tuple.tuple(float)(Life.now(l))
  let set{l: Life.lifetime}(n: Life.now(l))(m: LentFloatArray.mut(l))
      (i: int)(x: float): Tuple.tuple(LentFloatArray.mut(l))(Life.now(l))
end = struct
  --- The address of element i
  let element(p: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(p)) then Unsafe.slot(p)(i)
    else Unsafe.abort(1)

  let length{l: Life.lifetime}(n: Life.now(l))(v: LentFloatArray.share(l))
      : Tuple.tuple(int)(Life.now(l)) =
    Tuple.mk_tuple{int}{Life.now(l)}(Unsafe.peek(Unsafe.cast{int}(v)))(n)

  let get{l: Life.lifetime}(n: Life.now(l))(v: LentFloatArray.share(l))
      (i: int): Tuple.tuple(float)(Life.now(l)) =
    let x = Unsafe.float_of_bits(
      Unsafe.peek(element(Unsafe.cast{int}(v))(i))) in
    Tuple.mk_tuple{float}{Life.now(l)}(x)(n)

  let set{l: Life.lifetime}(n: Life.now(l))(m: LentFloatArray.mut(l))
      (i: int)(x: float): Tuple.tuple(LentFloatArray.mut(l))(Life.now(l)) =
    let p = Unsafe.cast{int}(m) in
    let _ = Unsafe.poke(element(p)(i))(Unsafe.bits_of_float(x)) in
    Tuple.mk_tuple{LentFloatArray.mut(l)}{Life.now(l)}(
      Unsafe.cast{LentFloatArray.mut(l)}(p))(n)
end
