--- Pairs as data: built from two values, taken apart by a match
module Tuple = struct
  data tuple: type -> type -> type where
    { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
    }

  let first{a}{b}(t: tuple(a)(b)): a =
    let (x, _) = t in x

  let second{a}{b}(t: tuple(a)(b)): b =
    let (_, y) = t in y

  let swap{a}{b}(t: tuple(a)(b)): tuple(b)(a) =
    let (x, y) = t in mk_tuple(y)(x)

end
