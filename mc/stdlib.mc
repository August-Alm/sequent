--- The standard library. The order matters: a module sees those before it.
module Stdlib = struct
  include Nat
  include Option
  include Result
  include Tuple
  include Pair
  include List
  include Vec
  include Array
  include Str
  include Int
  include Float
  include Io
  include Set
  include Dict
  include Borrow

  module LentStr = Lend(OwnedStr)
  module LentIntArray = Lend(OwnedIntArray)
  module LentFloatArray = Lend(OwnedFloatArray)

  include Lent

  type nat = Nat.nat
  type option(a: type) = Option.option(a)
  type result(e: type)(a:type) = Result.t(e)(a)
  type tuple(a: type)(b: type) = Tuple.tuple(a)(b)
  type pair(a: type)(b: type) = Pair.pair(a)(b)
  type list(a: type) = List.list(a)
  type vec(a: type)(n: Nat.nat) = Vec.vec(a)(n)
  type array(a: type) = Array.t(a)
  type int_array = IntArray.t
  type float_array = FloatArray.t
  type string = Str.t
  type file = Io.file
  type lifetime = Life.lifetime
  type bo(l: Life.lifetime)(a: type) = Bo.bo(l)(a)

end
