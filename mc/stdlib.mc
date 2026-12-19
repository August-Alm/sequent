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
  include Stringbuilder
  include Int
  include Float
  include Io
  include Set
  include Dict
  include Borrow
  include Task

  module LentStr = Lend(OwnedStr)
  module LentIntArray = Lend(OwnedIntArray)
  module LentFloatArray = Lend(OwnedFloatArray)

  include Lent

  type nat = Nat.t
  type option(a: type) = Option.t(a)
  type result(e: type)(a:type) = Result.t(e)(a)
  type tuple(a: type)(b: type) = Tuple.t(a)(b)
  type pair(a: type)(b: type) = Pair.t(a)(b)
  type list(a: type) = List.t(a)
  type vec(a: type)(n: Nat.t) = Vec.t(a)(n)
  type array(a: type) = Array.t(a)
  type int_array = IntArray.t
  type float_array = FloatArray.t
  type string = Str.t
  type file = Io.file
  type lifetime = Life.lifetime
  type bo(l: Life.lifetime)(a: type) = Bo.t(l)(a)
  type task = Task.t

end
