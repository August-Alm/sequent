--- Arrays: a number of elements at one address, read and written in place.
--- An array is linear: every operation gives it back, and free ends it.
--- The program aborts with code 1 at an index that is out of bounds, and
--- with code 2 at a negative number of elements. Needs Tuple and List.
module Array: sig
  type lin t: type -> type

  --- n elements, all init
  val make{a}(n: int)(init: a): t(a)
  --- n elements: f(0), f(1), .. f(n - 1), made in this order
  val make_with{a}(n: int)(f: int -> a): t(a)
  val length{a}(arr: t(a)): Tuple.t(int)(t(a))
  --- For 0 <= i < length
  val get{a}(arr: t(a))(i: int): Tuple.t(a)(t(a))
  val set{a}(arr: t(a))(i: int)(v: a): t(a)
  val free{a}(arr: t(a)): unit
  --- A new array of f of each element: let bs = Array.map(f)(&arr) in
  val map{a}{b}(f: a -> b)(arr: t(a)): Tuple.t(t(b))(t(a))
  --- f(xn)(... f(x2)(f(x1)(z)))
  val foldl{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): Tuple.t(b)(t(a))
  --- f(x1)(f(x2)(... f(xn)(z)))
  val foldr{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): Tuple.t(b)(t(a))
  val to_list{a}(arr: t(a)): Tuple.t(List.t(a))(t(a))
  --- The same, and the array ends as with free. Its elements are moved
  --- to f, not copied, and map_free puts the new ones in their place.
  val map_free{a}{b}(f: a -> b)(arr: t(a)): t(b)
  val foldl_free{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): b
  val foldr_free{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): b
  val to_list_free{a}(arr: t(a)): List.t(a)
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

  let put_with{a}(f: int -> a)(arr: int)(i: int): int =
    if(i == Unsafe.peek(arr)) then arr
    else
      let _ = Unsafe.put(Unsafe.slot(arr)(2 * i))(f(i)) in
      put_with{a}(f)(arr)(i + 1)

  let make_with{a}(n: int)(f: int -> a): t(a) =
    if(n < 0) then Unsafe.abort(2)
    else
      let arr = Unsafe.words(2 * n + 1) in
      let _ = Unsafe.poke(arr)(n) in
      put_with{a}(f)(arr)(0)

  let length{a}(arr: t(a)): Tuple.t(int)(t(a)) =
    Tuple.mk_tuple{int}{t(a)}(Unsafe.peek(arr))(arr)

  --- The address of element i
  let element(arr: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(arr)) then Unsafe.slot(arr)(2 * i)
    else Unsafe.abort(1)

  --- The element stays where it is: it is taken and put back
  let get{a}(arr: t(a))(i: int): Tuple.t(a)(t(a)) =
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

  let map{a}{b}(f: a -> b)(arr: t(a)): Tuple.t(t(b))(t(a)) =
    let n = Unsafe.peek(arr) in
    let res = Unsafe.words(2 * n + 1) in
    let _ = Unsafe.poke(res)(n) in
    Tuple.mk_tuple{t(b)}{t(a)}(map_from{a}{b}(f)(arr)(res)(0))(arr)

  --- From element i up to the last one
  let foldl_from{a}{b}(f: a -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == Unsafe.peek(arr)) then acc
    else
      let v = copy_at{a}(Unsafe.slot(arr)(2 * i)) in
      foldl_from{a}{b}(f)(arr)(i + 1)(f(v)(acc))

  let foldl{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): Tuple.t(b)(t(a)) =
    Tuple.mk_tuple{b}{t(a)}(foldl_from{a}{b}(f)(arr)(0)(z))(arr)

  --- From element i - 1 down to the first one
  let foldr_from{a}{b}(f: a -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == 0) then acc
    else
      let v = copy_at{a}(Unsafe.slot(arr)(2 * (i - 1))) in
      foldr_from{a}{b}(f)(arr)(i - 1)(f(v)(acc))

  let foldr{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): Tuple.t(b)(t(a)) =
    Tuple.mk_tuple{b}{t(a)}(foldr_from{a}{b}(f)(arr)(Unsafe.peek(arr))(z))(arr)

  let to_list{a}(arr: t(a)): Tuple.t(List.t(a))(t(a)) =
    foldr{a}{List.t(a)}(fun(x: a)(acc: List.t(a)) => List.cons{a}(x)(acc))
      (List.nil{a})(arr)

  --- The elements from i on are taken, and f of each is put in its place
  let map_taking{a}{b}(f: a -> b)(arr: int)(i: int): int =
    if(i == Unsafe.peek(arr)) then arr
    else
      let p = Unsafe.slot(arr)(2 * i) in
      let _ = Unsafe.put(p)(f(Unsafe.take{a}(p))) in
      map_taking{a}{b}(f)(arr)(i + 1)

  let map_free{a}{b}(f: a -> b)(arr: t(a)): t(b) =
    map_taking{a}{b}(f)(arr)(0)

  --- As foldl_from, but each element is taken; then the array is released
  let foldl_taking{a}{b}(f: a -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == Unsafe.peek(arr)) then
      let _ = Unsafe.release(arr) in
      acc
    else
      let v = Unsafe.take{a}(Unsafe.slot(arr)(2 * i)) in
      foldl_taking{a}{b}(f)(arr)(i + 1)(f(v)(acc))

  let foldl_free{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): b =
    foldl_taking{a}{b}(f)(arr)(0)(z)

  --- As foldr_from, but each element is taken; then the array is released
  let foldr_taking{a}{b}(f: a -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == 0) then
      let _ = Unsafe.release(arr) in
      acc
    else
      let v = Unsafe.take{a}(Unsafe.slot(arr)(2 * (i - 1))) in
      foldr_taking{a}{b}(f)(arr)(i - 1)(f(v)(acc))

  let foldr_free{a}{b}(f: a -> b -> b)(z: b)(arr: t(a)): b =
    foldr_taking{a}{b}(f)(arr)(Unsafe.peek(arr))(z)

  let to_list_free{a}(arr: t(a)): List.t(a) =
    foldr_free{a}{List.t(a)}
      (fun(x: a)(acc: List.t(a)) => List.cons{a}(x)(acc))(List.nil{a})(arr)
end

--- Arrays of ints: one word for each element, half of what Array takes.
--- The program aborts with the codes of Array.
module IntArray: sig
  type lin t

  --- n elements, all init
  val make(n: int)(init: int): t
  --- n elements: f(0), f(1), .. f(n - 1), made in this order
  val make_with(n: int)(f: int -> int): t
  val length(arr: t): Tuple.t(int)(t)
  --- For 0 <= i < length
  val get(arr: t)(i: int): Tuple.t(int)(t)
  val set(arr: t)(i: int)(v: int): t
  val free(arr: t): unit
  --- A new array of f of each element: let bs = IntArray.map(f)(&arr) in
  val map(f: int -> int)(arr: t): Tuple.t(t)(t)
  --- f(xn)(... f(x2)(f(x1)(z)))
  val foldl{b}(f: int -> b -> b)(z: b)(arr: t): Tuple.t(b)(t)
  --- f(x1)(f(x2)(... f(xn)(z)))
  val foldr{b}(f: int -> b -> b)(z: b)(arr: t): Tuple.t(b)(t)
  val to_list(arr: t): Tuple.t(List.t(int))(t)
  --- The same, and the array ends as with free. map_free puts the new
  --- elements in the place of the old ones.
  val map_free(f: int -> int)(arr: t): t
  val foldl_free{b}(f: int -> b -> b)(z: b)(arr: t): b
  val foldr_free{b}(f: int -> b -> b)(z: b)(arr: t): b
  val to_list_free(arr: t): List.t(int)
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

  let poke_with(f: int -> int)(arr: int)(i: int): int =
    if(i == Unsafe.peek(arr)) then arr
    else
      let _ = Unsafe.poke(Unsafe.slot(arr)(i))(f(i)) in
      poke_with(f)(arr)(i + 1)

  let make_with(n: int)(f: int -> int): t =
    if(n < 0) then Unsafe.abort(2)
    else
      let arr = Unsafe.words(n + 1) in
      let _ = Unsafe.poke(arr)(n) in
      poke_with(f)(arr)(0)

  let length(arr: t): Tuple.t(int)(t) =
    Tuple.mk_tuple{int}{t}(Unsafe.peek(arr))(arr)

  --- The address of element i
  let element(arr: int)(i: int): int =
    if(i < 0) then Unsafe.abort(1)
    else if(i < Unsafe.peek(arr)) then Unsafe.slot(arr)(i)
    else Unsafe.abort(1)

  let get(arr: t)(i: int): Tuple.t(int)(t) =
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

  let map(f: int -> int)(arr: t): Tuple.t(t)(t) =
    let n = Unsafe.peek(arr) in
    let res = Unsafe.words(n + 1) in
    let _ = Unsafe.poke(res)(n) in
    Tuple.mk_tuple{t}{t}(map_from(f)(arr)(res)(0))(arr)

  --- From element i up to the last one
  let foldl_from{b}(f: int -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == Unsafe.peek(arr)) then acc
    else
      let v = Unsafe.peek(Unsafe.slot(arr)(i)) in
      foldl_from{b}(f)(arr)(i + 1)(f(v)(acc))

  let foldl{b}(f: int -> b -> b)(z: b)(arr: t): Tuple.t(b)(t) =
    Tuple.mk_tuple{b}{t}(foldl_from{b}(f)(arr)(0)(z))(arr)

  --- From element i - 1 down to the first one
  let foldr_from{b}(f: int -> b -> b)(arr: int)(i: int)(acc: b): b =
    if(i == 0) then acc
    else
      let v = Unsafe.peek(Unsafe.slot(arr)(i - 1)) in
      foldr_from{b}(f)(arr)(i - 1)(f(v)(acc))

  let foldr{b}(f: int -> b -> b)(z: b)(arr: t): Tuple.t(b)(t) =
    Tuple.mk_tuple{b}{t}(foldr_from{b}(f)(arr)(Unsafe.peek(arr))(z))(arr)

  let to_list(arr: t): Tuple.t(List.t(int))(t) =
    foldr{List.t(int)}
      (fun(x: int)(acc: List.t(int)) => List.cons{int}(x)(acc))
      (List.nil{int})(arr)

  --- The array is its own result
  let map_free(f: int -> int)(arr: t): t = map_from(f)(arr)(arr)(0)

  let foldl_free{b}(f: int -> b -> b)(z: b)(arr: t): b =
    let acc = foldl_from{b}(f)(arr)(0)(z) in
    let _ = Unsafe.release(arr) in
    acc

  let foldr_free{b}(f: int -> b -> b)(z: b)(arr: t): b =
    let acc = foldr_from{b}(f)(arr)(Unsafe.peek(arr))(z) in
    let _ = Unsafe.release(arr) in
    acc

  let to_list_free(arr: t): List.t(int) =
    foldr_free{List.t(int)}
      (fun(x: int)(acc: List.t(int)) => List.cons{int}(x)(acc))
      (List.nil{int})(arr)
end

--- Arrays of floats: an IntArray of their bits.
--- The program aborts with the codes of Array.
module FloatArray: sig
  type lin t

  --- n elements, all init
  val make(n: int)(init: float): t
  --- n elements: f(0), f(1), .. f(n - 1), made in this order
  val make_with(n: int)(f: int -> float): t
  val length(arr: t): Tuple.t(int)(t)
  --- For 0 <= i < length
  val get(arr: t)(i: int): Tuple.t(float)(t)
  val set(arr: t)(i: int)(v: float): t
  val free(arr: t): unit
  --- A new array of f of each element: let bs = FloatArray.map(f)(&arr) in
  val map(f: float -> float)(arr: t): Tuple.t(t)(t)
  --- f(xn)(... f(x2)(f(x1)(z)))
  val foldl{b}(f: float -> b -> b)(z: b)(arr: t): Tuple.t(b)(t)
  --- f(x1)(f(x2)(... f(xn)(z)))
  val foldr{b}(f: float -> b -> b)(z: b)(arr: t): Tuple.t(b)(t)
  val to_list(arr: t): Tuple.t(List.t(float))(t)
  --- The same, and the array ends as with free. map_free puts the new
  --- elements in the place of the old ones.
  val map_free(f: float -> float)(arr: t): t
  val foldl_free{b}(f: float -> b -> b)(z: b)(arr: t): b
  val foldr_free{b}(f: float -> b -> b)(z: b)(arr: t): b
  val to_list_free(arr: t): List.t(float)
end = struct
  type t = IntArray.t

  let make(n: int)(init: float): t =
    IntArray.make(n)(Unsafe.bits_of_float(init))

  let make_with(n: int)(f: int -> float): t =
    IntArray.make_with(n)(fun(i: int) => Unsafe.bits_of_float(f(i)))

  let length(arr: t): Tuple.t(int)(t) = IntArray.length(arr)

  let get(arr: t)(i: int): Tuple.t(float)(t) =
    let (bits, arr) = IntArray.get(arr)(i) in
    Tuple.mk_tuple{float}{t}(Unsafe.float_of_bits(bits))(arr)

  let set(arr: t)(i: int)(v: float): t =
    IntArray.set(arr)(i)(Unsafe.bits_of_float(v))

  let free(arr: t): unit = IntArray.free(arr)

  let map(f: float -> float)(arr: t): Tuple.t(t)(t) =
    IntArray.map(fun(bits: int) =>
      Unsafe.bits_of_float(f(Unsafe.float_of_bits(bits))))(arr)

  let foldl{b}(f: float -> b -> b)(z: b)(arr: t): Tuple.t(b)(t) =
    IntArray.foldl{b}(fun(bits: int)(acc: b) =>
      f(Unsafe.float_of_bits(bits))(acc))(z)(arr)

  let foldr{b}(f: float -> b -> b)(z: b)(arr: t): Tuple.t(b)(t) =
    IntArray.foldr{b}(fun(bits: int)(acc: b) =>
      f(Unsafe.float_of_bits(bits))(acc))(z)(arr)

  let to_list(arr: t): Tuple.t(List.t(float))(t) =
    foldr{List.t(float)}
      (fun(x: float)(acc: List.t(float)) => List.cons{float}(x)(acc))
      (List.nil{float})(arr)

  let map_free(f: float -> float)(arr: t): t =
    IntArray.map_free(fun(bits: int) =>
      Unsafe.bits_of_float(f(Unsafe.float_of_bits(bits))))(arr)

  let foldl_free{b}(f: float -> b -> b)(z: b)(arr: t): b =
    IntArray.foldl_free{b}(fun(bits: int)(acc: b) =>
      f(Unsafe.float_of_bits(bits))(acc))(z)(arr)

  let foldr_free{b}(f: float -> b -> b)(z: b)(arr: t): b =
    IntArray.foldr_free{b}(fun(bits: int)(acc: b) =>
      f(Unsafe.float_of_bits(bits))(acc))(z)(arr)

  let to_list_free(arr: t): List.t(float) =
    foldr_free{List.t(float)}
      (fun(x: float)(acc: List.t(float)) => List.cons{float}(x)(acc))
      (List.nil{float})(arr)
end
