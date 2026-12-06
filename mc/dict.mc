--- Dictionaries: keys of a type with an order, each with a value.
--- A dictionary is linear: every operation gives it back, and free ends it.
--- Its keys are in order in one table, as the elements of a set are.
--- Needs ORDERED and Rows, which are in set.mc.
module Dict: functor (Key: ORDERED) -> sig
  type lin t: type -> type

  let make{a}(): t(a)
  --- The number of keys
  let size{a}(d: t(a)): Tuple.tuple(int)(t(a))
  --- The value of k, if it has one
  let find{a}(d: t(a))(k: Key.t): Tuple.tuple(Option.option(a))(t(a))
  --- k has the value v then, and no longer the one it had
  let add{a}(d: t(a))(k: Key.t)(v: a): t(a)
  let remove{a}(d: t(a))(k: Key.t): t(a)
  --- f(k1)(v1)(f(k2)(v2)(... f(kn)(vn)(z))), from the first key k1 to the
  --- last
  let fold{a}{b}(f: Key.t -> a -> b -> b)(z: b)(d: t(a)): Tuple.tuple(b)(t(a))
  --- From the first key to the last
  let to_list{a}(d: t(a))
    : Tuple.tuple(List.list(Tuple.tuple(Key.t)(a)))(t(a))
  let free{a}(d: t(a)): unit
end = functor (Key: ORDERED) => struct
  --- A table of rows of four words: a key and its value
  type t(a: type) = int

  let key(d: int)(i: int): Key.t = Rows.copy{Key.t}(Rows.row(d)(4)(i))

  let value{a}(d: int)(i: int): a = Rows.copy{a}(Rows.row(d)(4)(i) + 16)

  --- The first place from lo up to hi whose key is not before k
  let place(d: int)(k: Key.t)(lo: int)(hi: int): int =
    if(lo == hi) then lo
    else
      let mid = (lo + hi) / 2 in
      if(Key.less(key(d)(mid))(k)) then place(d)(k)(mid + 1)(hi)
      else place(d)(k)(lo)(mid)

  --- Whether k is at place i, which place gave
  let here(d: int)(k: Key.t)(i: int): bool =
    if(i == Rows.count(d)) then false else not(Key.less(k)(key(d)(i)))

  let make{a}(): t(a) = Rows.make()

  let size{a}(d: t(a)): Tuple.tuple(int)(t(a)) =
    Tuple.mk_tuple{int}{t(a)}(Rows.count(d))(d)

  let find{a}(d: t(a))(k: Key.t): Tuple.tuple(Option.option(a))(t(a)) =
    let i = place(d)(k)(0)(Rows.count(d)) in
    if(here(d)(k)(i)) then
      Tuple.mk_tuple{Option.option(a)}{t(a)}(Option.some{a}(value{a}(d)(i)))(d)
    else Tuple.mk_tuple{Option.option(a)}{t(a)}(Option.none{a})(d)

  let add{a}(d: t(a))(k: Key.t)(v: a): t(a) =
    let i = place(d)(k)(0)(Rows.count(d)) in
    if(here(d)(k)(i)) then
      let _ = Unsafe.put(Rows.drop{a}(Rows.row(d)(4)(i) + 16))(v) in
      d
    else
      let d = Rows.insert(d)(4)(i) in
      let _ = Unsafe.put(Rows.row(d)(4)(i))(k) in
      let _ = Unsafe.put(Rows.row(d)(4)(i) + 16)(v) in
      d

  let remove{a}(d: t(a))(k: Key.t): t(a) =
    let i = place(d)(k)(0)(Rows.count(d)) in
    if(here(d)(k)(i)) then
      let _ = Rows.drop{Key.t}(Rows.row(d)(4)(i)) in
      let _ = Rows.drop{a}(Rows.row(d)(4)(i) + 16) in
      Rows.delete(d)(4)(i)
    else d

  --- From row i - 1 down to the first one
  let fold_from{a}{b}(f: Key.t -> a -> b -> b)(d: int)(i: int)(acc: b): b =
    if(i == 0) then acc
    else
      fold_from{a}{b}(f)(d)(i - 1)(f(key(d)(i - 1))(value{a}(d)(i - 1))(acc))

  let fold{a}{b}(f: Key.t -> a -> b -> b)(z: b)(d: t(a))
      : Tuple.tuple(b)(t(a)) =
    Tuple.mk_tuple{b}{t(a)}(fold_from{a}{b}(f)(d)(Rows.count(d))(z))(d)

  let to_list{a}(d: t(a))
      : Tuple.tuple(List.list(Tuple.tuple(Key.t)(a)))(t(a)) =
    fold{a}{List.list(Tuple.tuple(Key.t)(a))}
      (fun(k: Key.t)(v: a)(acc: List.list(Tuple.tuple(Key.t)(a))) =>
        List.cons{Tuple.tuple(Key.t)(a)}(Tuple.mk_tuple{Key.t}{a}(k)(v))(acc))
      (List.nil{Tuple.tuple(Key.t)(a)})(d)

  let drop_from{a}(d: int)(i: int): int =
    if(i == Rows.count(d)) then d
    else
      let _ = Rows.drop{Key.t}(Rows.row(d)(4)(i)) in
      let _ = Rows.drop{a}(Rows.row(d)(4)(i) + 16) in
      drop_from{a}(d)(i + 1)

  let free{a}(d: t(a)): unit =
    let _ = Unsafe.release(drop_from{a}(d)(0)) in
    ()
end
