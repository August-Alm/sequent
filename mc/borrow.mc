--- Lending: a linear value is put away for a lifetime, and meanwhile other
--- hands read and write it. A lifetime has one key, and every read and
--- write takes the key. When the key is given up the lifetime is over, and
--- what was lent comes back. Needs Tuple, Str and Array.

--- Lifetimes
module Life: sig
  --- The kind of lifetimes: a lifetime is a type of this kind, never a value
  data lifetime: type where
    { always: lifetime
    ; meet: lifetime -> lifetime -> lifetime
    }
  --- The key of the lifetime l, while it runs
  type lin now: lifetime -> type
  --- That the lifetime l is over
  type ended: lifetime -> type
  --- A lifetime that has begun: let Life.begun(n) = Life.start() in
  data lin life: type where
    { begun: {l: lifetime} now(l) -> life
    }

  val start(): life
  val finish{l: lifetime}(n: now(l)): ended(l)
  --- The key of the time in which both a and b run, and the two back
  val both{a: lifetime}{b: lifetime}(x: now(a))(y: now(b)): now(meet(a)(b))
  val apart{a: lifetime}{b: lifetime}(n: now(meet(a)(b)))
    : Tuple.tuple(now(a))(now(b))
  --- A new lifetime for f alone, which has to finish it
  val scope{lin a}(f: {l: lifetime} now(l) -o a): a
end = struct
  data lifetime: type where
    { always: lifetime
    ; meet: lifetime -> lifetime -> lifetime
    }
  type now(l: lifetime) = unit
  type ended(l: lifetime) = unit
  data lin life: type where
    { begun: {l: lifetime} now(l) -> life
    }

  let start(): life = begun{always}(())
  let finish{l: lifetime}(n: now(l)): ended(l) = n
  let both{a: lifetime}{b: lifetime}(x: now(a))(y: now(b)): now(meet(a)(b)) =
    ()
  let apart{a: lifetime}{b: lifetime}(n: now(meet(a)(b)))
      : Tuple.tuple(now(a))(now(b)) =
    Tuple.mk_tuple{now(a)}{now(b)}(())(())
  let scope{lin a}(f: {l: lifetime} now(l) -o a): a = f{always}(())
end

--- What is lent out for a lifetime
module Borrow: sig
  --- An a that comes back when l is over
  type lin lend: Life.lifetime -> type -> type

  --- Puts x away until l is over
  val hold{l: Life.lifetime}{lin a}(x: a): lend(l)(a)
  val reclaim{l: Life.lifetime}{lin a}(x: lend(l)(a))(e: Life.ended(l)): a
end = struct
  type lend(l: Life.lifetime)(a: type) = a

  let hold{l: Life.lifetime}{lin a}(x: a): lend(l)(a) = x
  let reclaim{l: Life.lifetime}{lin a}(x: lend(l)(a))(e: Life.ended(l)): a = x
end

--- What can be lent out
signature OWNED = sig
  type lin t
  --- A t in another hand, which does not own it
  type alias
  --- The other hand, and x back
  val alias(x: t): Tuple.tuple(alias)(t)
end

--- Lending for one such type
module Lend: functor (R: OWNED) -> sig
  --- An R.t to read while l runs
  type share: Life.lifetime -> type
  --- An R.t to read and write while l runs, in one hand
  type lin mut: Life.lifetime -> type

  val lend{l: Life.lifetime}(x: R.t)
    : Tuple.tuple(share(l))(Borrow.lend(l)(R.t))
  val lend_mut{l: Life.lifetime}(x: R.t)
    : Tuple.tuple(mut(l))(Borrow.lend(l)(R.t))
  val share{l: Life.lifetime}(m: mut(l)): share(l)
  val drop{l: Life.lifetime}(m: mut(l)): unit
  --- To read for the shorter time b; the writer comes back when b is over
  val relend{a: Life.lifetime}{b: Life.lifetime}(m: mut(a))
    : Tuple.tuple(share(Life.meet(b)(a)))(Borrow.lend(b)(mut(a)))
end = functor (R: OWNED) => struct
  type share(l: Life.lifetime) = R.alias
  type mut(l: Life.lifetime) = R.alias

  let lend{l: Life.lifetime}(x: R.t)
      : Tuple.tuple(share(l))(Borrow.lend(l)(R.t)) =
    let (p, x) = R.alias(x) in
    Tuple.mk_tuple{share(l)}{Borrow.lend(l)(R.t)}(p)(Borrow.hold{l}{R.t}(x))

  let lend_mut{l: Life.lifetime}(x: R.t)
      : Tuple.tuple(mut(l))(Borrow.lend(l)(R.t)) =
    let (p, x) = R.alias(x) in
    Tuple.mk_tuple{mut(l)}{Borrow.lend(l)(R.t)}(p)(Borrow.hold{l}{R.t}(x))

  let share{l: Life.lifetime}(m: mut(l)): share(l) = m
  let drop{l: Life.lifetime}(m: mut(l)): unit = ()

  let relend{a: Life.lifetime}{b: Life.lifetime}(m: mut(a))
      : Tuple.tuple(share(Life.meet(b)(a)))(Borrow.lend(b)(mut(a))) =
    Tuple.mk_tuple{share(Life.meet(b)(a))}{Borrow.lend(b)(mut(a))}(m)(
      Borrow.hold{b}{mut(a)}(m))
end

--- Computations that need the key of a lifetime to run. With return and
--- bind, do Bo { .. } is a number of steps that pass the key on unseen.
module Bo: sig
  type lin bo: Life.lifetime -> type -> type

  val return{l: Life.lifetime}{lin a}(x: a): bo(l)(a)
  val bind{l: Life.lifetime}{lin a}{lin b}(m: bo(l)(a))(f: a -o bo(l)(b))
    : bo(l)(b)
  --- A step that takes the key and gives it back, as a computation
  val lift{l: Life.lifetime}{lin a}
      (f: Life.now(l) -o Tuple.tuple(a)(Life.now(l))): bo(l)(a)
  --- What m gives, and the key back: let x = Bo.run(&n)(m) in
  val run{l: Life.lifetime}{lin a}(n: Life.now(l))(m: bo(l)(a))
    : Tuple.tuple(a)(Life.now(l))
end = struct
  type bo(l: Life.lifetime)(a: type) =
    Life.now(l) -o Tuple.tuple(a)(Life.now(l))

  let return{l: Life.lifetime}{lin a}(x: a): bo(l)(a) =
    fun(n: Life.now(l)) =o Tuple.mk_tuple{a}{Life.now(l)}(x)(n)

  let bind{l: Life.lifetime}{lin a}{lin b}
      (m: bo(l)(a))(f: a -o bo(l)(b)): bo(l)(b) =
    fun(n: Life.now(l)) =o
      let (x, n) = m(n) in
      f(x)(n)

  let lift{l: Life.lifetime}{lin a}
      (f: Life.now(l) -o Tuple.tuple(a)(Life.now(l))): bo(l)(a) =
    f

  let run{l: Life.lifetime}{lin a}
      (n: Life.now(l))(m: bo(l)(a)): Tuple.tuple(a)(Life.now(l)) =
    m(n)
end

--- Strings as what can be lent out. Unsafe: a string is its address.
module OwnedStr: sig
  type t = Str.t
  type alias
  val alias(s: Str.t): Tuple.tuple(alias)(Str.t)
end = struct
  type t = Str.t
  type alias = int

  let alias(s: Str.t): Tuple.tuple(int)(Str.t) =
    let p = Unsafe.cast{int}(s) in
    Tuple.mk_tuple{int}{Str.t}(p)(Unsafe.cast{Str.t}(p))
end

--- Arrays of ints as what can be lent out. Unsafe, as OwnedStr is.
module OwnedIntArray: sig
  type t = IntArray.t
  type alias
  val alias(arr: IntArray.t): Tuple.tuple(alias)(IntArray.t)
end = struct
  type t = IntArray.t
  type alias = int

  let alias(arr: IntArray.t): Tuple.tuple(int)(IntArray.t) =
    let p = Unsafe.cast{int}(arr) in
    Tuple.mk_tuple{int}{IntArray.t}(p)(Unsafe.cast{IntArray.t}(p))
end

--- Arrays of floats as what can be lent out. Unsafe, as OwnedStr is.
module OwnedFloatArray: sig
  type t = FloatArray.t
  type alias
  val alias(arr: FloatArray.t): Tuple.tuple(alias)(FloatArray.t)
end = struct
  type t = FloatArray.t
  type alias = int

  let alias(arr: FloatArray.t): Tuple.tuple(int)(FloatArray.t) =
    let p = Unsafe.cast{int}(arr) in
    Tuple.mk_tuple{int}{FloatArray.t}(p)(Unsafe.cast{FloatArray.t}(p))
end
