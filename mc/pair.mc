--- Pairs as codata: observed by fst and snd. Needs Tuple.
module Pair = struct
  code t: type -> type -> type where
    { fst: {a}{b} t(a)(b) -> a
    ; snd: {a}{b} t(a)(b) -> b
    }

  let make{a}{b}(x: a)(y: b): t(a)(b) =
    new t(a)(b) { fst => x; snd => y }

  let swap{a}{b}(p: t(a)(b)): t(b)(a) =
    new t(b)(a) { fst => snd(p); snd => fst(p) }

  let to_tuple{a}{b}(p: t(a)(b)): Tuple.t(a)(b) =
    Tuple.mk_tuple(fst(p))(snd(p))

  let of_tuple{a}{b}(t: Tuple.t(a)(b)): t(a)(b) =
    let (x, y) = t in
    new t(a)(b) { fst => x; snd => y }

end
