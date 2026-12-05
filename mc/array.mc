--- Arrays: a number of elements at one address, read and written in place.
--- An array is linear: every operation gives it back, and free ends it.
module Array: sig
  type lin t: type -> type

  --- n elements, all init
  let make{a}(n: int)(init: a): t(a)
  let length{a}(arr: t(a)): Tuple.tuple(int)(t(a))
  --- The program stops unless 0 <= i < length
  let get{a}(arr: t(a))(i: int): Tuple.tuple(a)(t(a))
  let set{a}(arr: t(a))(i: int)(v: a): t(a)
  let free{a}(arr: t(a)): unit
end = struct
  --- The address of a word with the number of words after it, two for
  --- each element
  type t(a: type) = int

  let put_from{a}(arr: int)(w: int)(v: a): int =
    if(w == Unsafe.peek(arr)) then arr
    else
      let _ = Unsafe.put(Unsafe.slot(arr)(w))(v) in
      put_from{a}(arr)(w + 2)(v)

  --- A negative n asks for a negative number of words, which stops the
  --- program
  let make{a}(n: int)(init: a): t(a) =
    let arr = Unsafe.words(2 * n + 1) in
    let _ = Unsafe.poke(arr)(2 * n) in
    put_from{a}(arr)(0)(init)

  let length{a}(arr: t(a)): Tuple.tuple(int)(t(a)) =
    Tuple.mk_tuple{int}{t(a)}(Unsafe.peek(arr) / 2)(arr)

  --- The element stays where it is: it is taken and put back
  let get{a}(arr: t(a))(i: int): Tuple.tuple(a)(t(a)) =
    let p = Unsafe.slot(arr)(2 * i) in
    let v = Unsafe.take{a}(p) in
    let _ = Unsafe.put(p)(v) in
    Tuple.mk_tuple{a}{t(a)}(v)(arr)

  --- The element that was there is taken, and with that dropped
  let set{a}(arr: t(a))(i: int)(v: a): t(a) =
    let p = Unsafe.slot(arr)(2 * i) in
    let old = Unsafe.take{a}(p) in
    let _ = Unsafe.put(p)(v) in
    arr

  let take_from{a}(arr: int)(w: int): int =
    if(w == Unsafe.peek(arr)) then arr
    else
      let old = Unsafe.take{a}(Unsafe.slot(arr)(w)) in
      take_from{a}(arr)(w + 2)

  let free{a}(arr: t(a)): unit =
    let _ = Unsafe.release(take_from{a}(arr)(0)) in
    ()
end

--- Arrays of ints: one word for each element, half of what Array takes
module IntArray: sig
  type lin t

  --- n elements, all init
  let make(n: int)(init: int): t
  let length(arr: t): Tuple.tuple(int)(t)
  --- The program stops unless 0 <= i < length
  let get(arr: t)(i: int): Tuple.tuple(int)(t)
  let set(arr: t)(i: int)(v: int): t
  let free(arr: t): unit
end = struct
  --- The address of a word with the number of elements, which follow it
  type t = int

  let poke_from(arr: int)(i: int)(v: int): int =
    if(i == Unsafe.peek(arr)) then arr
    else
      let _ = Unsafe.poke(Unsafe.slot(arr)(i))(v) in
      poke_from(arr)(i + 1)(v)

  --- A negative n is passed on, and stops the program
  let make(n: int)(init: int): t =
    let arr = Unsafe.words(if(n < 0) then n else n + 1) in
    let _ = Unsafe.poke(arr)(n) in
    poke_from(arr)(0)(init)

  let length(arr: t): Tuple.tuple(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek(arr))(arr)

  let get(arr: t)(i: int): Tuple.tuple(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek(Unsafe.slot(arr)(i)))(arr)

  let set(arr: t)(i: int)(v: int): t =
    let _ = Unsafe.poke(Unsafe.slot(arr)(i))(v) in
    arr

  let free(arr: t): unit =
    let _ = Unsafe.release(arr) in
    ()
end
