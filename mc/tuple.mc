--- Pairs as data: built from two values, taken apart by a match
module Tuple = struct
  data tuple: type -> type -> type where
    { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
    }

  let first{a}{b}(t: tuple(a)(b)): a =
    match t with
    { mk_tuple{_}{_}(x)(y) => x
    }

  let second{a}{b}(t: tuple(a)(b)): b =
    match t with
    { mk_tuple{_}{_}(x)(y) => y
    }

  let swap{a}{b}(t: tuple(a)(b)): tuple(b)(a) =
    match t with
    { mk_tuple{_}{_}(x)(y) => mk_tuple{b}{a}(y)(x)
    }
end
