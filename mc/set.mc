--- Sets of the values of a type with an order.
--- A set is linear: every operation gives it back, and free ends it.
--- Its elements are in order in one table. To find one takes about log n
--- comparisons; to add or remove one moves those after it.

--- A type whose values are in an order
signature ORDERED = sig
  type t
  --- x is before y
  val less(x: t)(y: t): bool
end

--- Tables of rows for Set and Dict: a number of rows of w words each at one
--- address, with room for more. Unsafe: a table is its address, and
--- nothing is checked.
module Rows = struct
  --- A table is the address of two words, the number of rows and the
  --- number there is room for, which the rows follow
  let make(): int = Unsafe.words(2)

  let count(t: int): int = Unsafe.peek(t)

  --- The address of row i
  let row(t: int)(w: int)(i: int): int = t + 16 + 8 * w * i

  --- The bytes may overlap
  let extern move(to: int)(from: int)(bytes: int): int = "memmove"

  --- The table with room for one more row: a larger one if it is full
  let roomy(t: int)(w: int): int =
    let n = Unsafe.peek(t) in
    if(n < Unsafe.peek(t + 8)) then t
    else
      let room = 2 * n + 4 in
      let u = Unsafe.words(2 + w * room) in
      let _ = Unsafe.poke(u)(n) in
      let _ = Unsafe.poke(u + 8)(room) in
      let _ = move(u + 16)(t + 16)(8 * w * n) in
      let _ = Unsafe.release(t) in
      u

  --- With a new row i, whose words hold nothing yet; the rows from there
  --- on are one further
  let insert(t: int)(w: int)(i: int): int =
    let t = roomy(t)(w) in
    let n = Unsafe.peek(t) in
    let _ = move(row(t)(w)(i + 1))(row(t)(w)(i))(8 * w * (n - i)) in
    let _ = Unsafe.poke(t)(n + 1) in
    t

  --- Without row i, whose words must hold nothing any more
  let delete(t: int)(w: int)(i: int): int =
    let n = Unsafe.peek(t) in
    let _ = move(row(t)(w)(i))(row(t)(w)(i + 1))(8 * w * (n - i - 1)) in
    let _ = Unsafe.poke(t)(n - 1) in
    t

  --- The value at p, which stays there: it is taken and put back
  let copy{a}(p: int): a =
    let v = Unsafe.take{a}(p) in
    let _ = Unsafe.put(p)(v) in
    v

  --- The value at p is taken, and with that dropped
  let drop{a}(p: int): int =
    let old = Unsafe.take{a}(p) in
    p
end

module Set: functor (Elt: ORDERED) -> sig
  type lin t

  val make(): t
  val size(s: t): Tuple.tuple(int)(t)
  val mem(s: t)(x: Elt.t): Tuple.tuple(bool)(t)
  val add(s: t)(x: Elt.t): t
  val remove(s: t)(x: Elt.t): t
  --- f(x1)(f(x2)(... f(xn)(z))), from the first element x1 to the last
  val fold{b}(f: Elt.t -> b -> b)(z: b)(s: t): Tuple.tuple(b)(t)
  --- From the first element to the last
  val to_list(s: t): Tuple.tuple(List.list(Elt.t))(t)
  val free(s: t): unit
end = functor (Elt: ORDERED) => struct
  --- A table of rows of two words: an element each
  type t = int

  let at(s: int)(i: int): Elt.t = Rows.copy{Elt.t}(Rows.row(s)(2)(i))

  --- The first place from lo up to hi whose element is not before x
  let place(s: int)(x: Elt.t)(lo: int)(hi: int): int =
    if(lo == hi) then lo
    else
      let mid = (lo + hi) / 2 in
      if(Elt.less(at(s)(mid))(x)) then place(s)(x)(mid + 1)(hi)
      else place(s)(x)(lo)(mid)

  --- Whether x is at place i, which place gave
  let here(s: int)(x: Elt.t)(i: int): bool =
    if(i == Rows.count(s)) then false else not(Elt.less(x)(at(s)(i)))

  let make(): t = Rows.make()

  let size(s: t): Tuple.tuple(int)(t) =
    Tuple.mk_tuple{int}{t}(Rows.count(s))(s)

  let mem(s: t)(x: Elt.t): Tuple.tuple(bool)(t) =
    Tuple.mk_tuple{bool}{t}(here(s)(x)(place(s)(x)(0)(Rows.count(s))))(s)

  let add(s: t)(x: Elt.t): t =
    let i = place(s)(x)(0)(Rows.count(s)) in
    if(here(s)(x)(i)) then s
    else
      let s = Rows.insert(s)(2)(i) in
      let _ = Unsafe.put(Rows.row(s)(2)(i))(x) in
      s

  let remove(s: t)(x: Elt.t): t =
    let i = place(s)(x)(0)(Rows.count(s)) in
    if(here(s)(x)(i)) then
      let _ = Rows.drop{Elt.t}(Rows.row(s)(2)(i)) in
      Rows.delete(s)(2)(i)
    else s

  --- From element i - 1 down to the first one
  let fold_from{b}(f: Elt.t -> b -> b)(s: int)(i: int)(acc: b): b =
    if(i == 0) then acc
    else fold_from{b}(f)(s)(i - 1)(f(at(s)(i - 1))(acc))

  let fold{b}(f: Elt.t -> b -> b)(z: b)(s: t): Tuple.tuple(b)(t) =
    Tuple.mk_tuple{b}{t}(fold_from{b}(f)(s)(Rows.count(s))(z))(s)

  let to_list(s: t): Tuple.tuple(List.list(Elt.t))(t) =
    fold{List.list(Elt.t)}
      (fun(x: Elt.t)(acc: List.list(Elt.t)) => List.cons{Elt.t}(x)(acc))
      (List.nil{Elt.t})(s)

  let drop_from(s: int)(i: int): int =
    if(i == Rows.count(s)) then s
    else
      let _ = Rows.drop{Elt.t}(Rows.row(s)(2)(i)) in
      drop_from(s)(i + 1)

  let free(s: t): unit =
    let _ = Unsafe.release(drop_from(s)(0)) in
    ()
end
