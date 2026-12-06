--- Arrays: a number of elements at one address, read and written in place.
--- An array is linear: every operation gives it back, and free ends it.
--- The program aborts with code 1 at an index that is out of bounds, and
--- with code 2 at a negative number of elements. Needs Tuple and List.
module Array: sig
  type lin t: type -> type

  --- n elements, all init
  let make{a}(n: int)(init: a): t(a)
  let length{a}(arr: t(a)): Tuple.tuple(int)(t(a))
  --- For 0 <= i < length
  let get{a}(arr: t(a))(i: int): Tuple.tuple(a)(t(a))
  let set{a}(arr: t(a))(i: int)(v: a): t(a)
  let free{a}(arr: t(a)): unit
  --- A new array of f of each element: let bs = Array.map(f)(&arr) in
  let map{a}{b}(f: a -> b)(arr: t(a)): Tuple.tuple(t(b))(t(a))
  --- f(x1)(f(x2)(... f(xn)(z)))
  let fold{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): Tuple.tuple(b)(t(a))
  let to_list{a}(arr: t(a)): Tuple.tuple(List.list(a))(t(a))
end = struct
  --- The address of a word with the number of elements, which follow it
  --- with two words each
  type t(a: type) = int

  let put_from{a}(arr: int)(i: int)(v: a): int =
    if(i == Unsafe.peek(arr)) then arr
    else
      let _ = Unsafe.put(Unsafe.slot(arr)(2 * i))(v) in
      put_from{a}(arr)(i + 1)(v)

  let make{a}(n: int)(init: a): t(a) =
    if(n < 0) then Unsafe.abort(2)
    else
      let arr = Unsafe.words(2 * n + 1) in
      let _ = Unsafe.poke(arr)(n) in
      put_from{a}(arr)(0)(init)

  let length{a}(arr: t(a)): Tuple.tuple(int)(t(a)) =
    Tuple.mk_tuple{int}{t(a)}(Unsafe.peek(arr))(arr)

  --- The address of element i
  let element(arr: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(arr)) then Unsafe.slot(arr)(2 * i)
    else Unsafe.abort(1)

  --- The element stays where it is: it is taken and put back
  let get{a}(arr: t(a))(i: int): Tuple.tuple(a)(t(a)) =
    let p = element(arr)(i) in
    let v = Unsafe.take{a}(p) in
    let _ = Unsafe.put(p)(v) in
    Tuple.mk_tuple{a}{t(a)}(v)(arr)

  --- The element that was there is taken, and with that dropped
  let set{a}(arr: t(a))(i: int)(v: a): t(a) =
    let p = element(arr)(i) in
    let old = Unsafe.take{a}(p) in
    let _ = Unsafe.put(p)(v) in
    arr

  let take_from{a}(arr: int)(i: int): int =
    if(i == Unsafe.peek(arr)) then arr
    else
      let old = Unsafe.take{a}(Unsafe.slot(arr)(2 * i)) in
      take_from{a}(arr)(i + 1)

  let free{a}(arr: t(a)): unit =
    let _ = Unsafe.release(take_from{a}(arr)(0)) in
    ()

  --- The value at p, which stays there: it is taken and put back
  let copy_at{a}(p: int): a =
    let v = Unsafe.take{a}(p) in
    let _ = Unsafe.put(p)(v) in
    v

  let map_from{a}{b}(f: a -> b)(arr: int)(res: int)(i: int): int =
    if(i == Unsafe.peek(arr)) then res
    else
      let v = f(copy_at{a}(Unsafe.slot(arr)(2 * i))) in
      let _ = Unsafe.put(Unsafe.slot(res)(2 * i))(v) in
      map_from{a}{b}(f)(arr)(res)(i + 1)

  let map{a}{b}(f: a -> b)(arr: t(a)): Tuple.tuple(t(b))(t(a)) =
    let n = Unsafe.peek(arr) in
    let res = Unsafe.words(2 * n + 1) in
    let _ = Unsafe.poke(res)(n) in
    Tuple.mk_tuple{t(b)}{t(a)}(map_from{a}{b}(f)(arr)(res)(0))(arr)

  --- From element i - 1 down to the first one
  let fold_from{a}{b}(f: a -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == 0) then acc
    else
      let v = copy_at{a}(Unsafe.slot(arr)(2 * (i - 1))) in
      fold_from{a}{b}(f)(arr)(i - 1)(f(v)(acc))

  let fold{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): Tuple.tuple(b)(t(a)) =
    Tuple.mk_tuple{b}{t(a)}(fold_from{a}{b}(f)(arr)(Unsafe.peek(arr))(z))(arr)

  let to_list{a}(arr: t(a)): Tuple.tuple(List.list(a))(t(a)) =
    fold{a}{List.list(a)}(fun(x: a)(acc: List.list(a)) => List.cons{a}(x)(acc))
      (List.nil{a})(arr)
end

--- Arrays of ints: one word for each element, half of what Array takes.
--- The program aborts with the codes of Array.
module IntArray: sig
  type lin t

  --- n elements, all init
  let make(n: int)(init: int): t
  let length(arr: t): Tuple.tuple(int)(t)
  --- For 0 <= i < length
  let get(arr: t)(i: int): Tuple.tuple(int)(t)
  let set(arr: t)(i: int)(v: int): t
  let free(arr: t): unit
  --- A new array of f of each element: let bs = IntArray.map(f)(&arr) in
  let map(f: int -> int)(arr: t): Tuple.tuple(t)(t)
  --- f(x1)(f(x2)(... f(xn)(z)))
  let fold{b}(f: int -> b -> b)(z: b)(arr: t): Tuple.tuple(b)(t)
  let to_list(arr: t): Tuple.tuple(List.list(int))(t)
end = struct
  --- The address of a word with the number of elements, which follow it
  type t = int

  let poke_from(arr: int)(i: int)(v: int): int =
    if(i == Unsafe.peek(arr)) then arr
    else
      let _ = Unsafe.poke(Unsafe.slot(arr)(i))(v) in
      poke_from(arr)(i + 1)(v)

  let make(n: int)(init: int): t =
    if(n < 0) then Unsafe.abort(2)
    else
      let arr = Unsafe.words(n + 1) in
      let _ = Unsafe.poke(arr)(n) in
      poke_from(arr)(0)(init)

  let length(arr: t): Tuple.tuple(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek(arr))(arr)

  --- The address of element i
  let element(arr: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(arr)) then Unsafe.slot(arr)(i)
    else Unsafe.abort(1)

  let get(arr: t)(i: int): Tuple.tuple(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek(element(arr)(i)))(arr)

  let set(arr: t)(i: int)(v: int): t =
    let _ = Unsafe.poke(element(arr)(i))(v) in
    arr

  let free(arr: t): unit =
    let _ = Unsafe.release(arr) in
    ()

  let map_from(f: int -> int)(arr: int)(res: int)(i: int): int =
    if(i == Unsafe.peek(arr)) then res
    else
      let v = f(Unsafe.peek(Unsafe.slot(arr)(i))) in
      let _ = Unsafe.poke(Unsafe.slot(res)(i))(v) in
      map_from(f)(arr)(res)(i + 1)

  let map(f: int -> int)(arr: t): Tuple.tuple(t)(t) =
    let n = Unsafe.peek(arr) in
    let res = Unsafe.words(n + 1) in
    let _ = Unsafe.poke(res)(n) in
    Tuple.mk_tuple{t}{t}(map_from(f)(arr)(res)(0))(arr)

  --- From element i - 1 down to the first one
  let fold_from{b}(f: int -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == 0) then acc
    else
      let v = Unsafe.peek(Unsafe.slot(arr)(i - 1)) in
      fold_from{b}(f)(arr)(i - 1)(f(v)(acc))

  let fold{b}(f: int -> b -> b)(z: b)(arr: t): Tuple.tuple(b)(t) =
    Tuple.mk_tuple{b}{t}(fold_from{b}(f)(arr)(Unsafe.peek(arr))(z))(arr)

  let to_list(arr: t): Tuple.tuple(List.list(int))(t) =
    fold{List.list(int)}
      (fun(x: int)(acc: List.list(int)) => List.cons{int}(x)(acc))
      (List.nil{int})(arr)
end

--- Arrays of floats: an IntArray of their bits.
--- The program aborts with the codes of Array.
module FloatArray: sig
  type lin t

  --- n elements, all init
  let make(n: int)(init: float): t
  let length(arr: t): Tuple.tuple(int)(t)
  --- For 0 <= i < length
  let get(arr: t)(i: int): Tuple.tuple(float)(t)
  let set(arr: t)(i: int)(v: float): t
  let free(arr: t): unit
  --- A new array of f of each element: let bs = FloatArray.map(f)(&arr) in
  let map(f: float -> float)(arr: t): Tuple.tuple(t)(t)
  --- f(x1)(f(x2)(... f(xn)(z)))
  let fold{b}(f: float -> b -> b)(z: b)(arr: t): Tuple.tuple(b)(t)
  let to_list(arr: t): Tuple.tuple(List.list(float))(t)
end = struct
  type t = IntArray.t

  let make(n: int)(init: float): t =
    IntArray.make(n)(Unsafe.bits_of_float(init))

  let length(arr: t): Tuple.tuple(int)(t) = IntArray.length(arr)

  let get(arr: t)(i: int): Tuple.tuple(float)(t) =
    let (bits, arr) = IntArray.get(arr)(i) in
    Tuple.mk_tuple{float}{t}(Unsafe.float_of_bits(bits))(arr)

  let set(arr: t)(i: int)(v: float): t =
    IntArray.set(arr)(i)(Unsafe.bits_of_float(v))

  let free(arr: t): unit = IntArray.free(arr)

  let map(f: float -> float)(arr: t): Tuple.tuple(t)(t) =
    IntArray.map(fun(bits: int) =>
      Unsafe.bits_of_float(f(Unsafe.float_of_bits(bits))))(arr)

  let fold{b}(f: float -> b -> b)(z: b)(arr: t): Tuple.tuple(b)(t) =
    IntArray.fold{b}(fun(bits: int)(acc: b) =>
      f(Unsafe.float_of_bits(bits))(acc))(z)(arr)

  let to_list(arr: t): Tuple.tuple(List.list(float))(t) =
    fold{List.list(float)}
      (fun(x: float)(acc: List.list(float)) => List.cons{float}(x)(acc))
      (List.nil{float})(arr)
end
