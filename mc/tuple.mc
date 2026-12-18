--- Pairs as data: built from two values, taken apart by a match
module Tuple = struct
  data t: type -> type -> type where
    { mk_tuple: {a}{b} a -> b -> t(a)(b)
    }

  let first{a}{b}(t: t(a)(b)): a =
    let (x, _) = t in x

  let second{a}{b}(t: t(a)(b)): b =
    let (_, y) = t in y

  let swap{a}{b}(t: t(a)(b)): t(b)(a) =
    let (x, y) = t in mk_tuple(y)(x)

end
