--- Pairs as codata: observed by fst and snd. Needs Tuple.
module Pair = struct
  code pair: type -> type -> type where
    { fst: {a}{b} pair(a)(b) -> a
    ; snd: {a}{b} pair(a)(b) -> b
    }

  let make{a}{b}(x: a)(y: b): pair(a)(b) =
    new pair(a)(b) { fst => x; snd => y }

  let swap{a}{b}(p: pair(a)(b)): pair(b)(a) =
    new pair(b)(a) { fst => snd{a}{b}(p); snd => fst{a}{b}(p) }

  let to_tuple{a}{b}(p: pair(a)(b)): Tuple.tuple(a)(b) =
    Tuple.mk_tuple{a}{b}(fst{a}{b}(p))(snd{a}{b}(p))

  let of_tuple{a}{b}(t: Tuple.tuple(a)(b)): pair(a)(b) =
    match t with
    { Tuple.mk_tuple{_}{_}(x)(y) => new pair(a)(b) { fst => x; snd => y }
    }
end
