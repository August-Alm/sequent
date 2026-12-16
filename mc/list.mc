--- Lists. Needs Option and Tuple.
module List = struct
  data list: type -> type where
    { nil: {a} list(a)
    ; cons: {a} a -> list(a) -> list(a)
    }

  let length{a}(xs: list(a)): int =
    match xs with
    { nil => 0
    ; cons(x)(rest) => 1 + length(rest)
    }

  let append{a}(xs: list(a))(ys: list(a)): list(a) =
    match xs with
    { nil => ys
    ; cons(x)(rest) => cons(x)(append(rest)(ys))
    }

  --- The elements of xs in reverse order, before those of acc
  let rev_onto{a}(xs: list(a))(acc: list(a)): list(a) =
    match xs with
    { nil => acc
    ; cons(x)(rest) => rev_onto(rest)(cons(x)(acc))
    }

  let reverse{a}(xs: list(a)): list(a) =
    rev_onto(xs)(nil)

  let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
    match xs with
    { nil => nil
    ; cons(x)(rest) => cons(f(x))(map(f)(rest))
    }

  let foldr{a}{b}(f: a -> b -> b)(z: b)(xs: list(a)): b =
    match xs with
    { nil => z
    ; cons(x)(rest) => f(x)(foldr(f)(z)(rest))
    }

  let foldl{a}{b}(f: a -> b -> b)(z: b)(xs: list(a)): b =
    match xs with
    { nil => z
    ; cons(x)(rest) => foldl(f)(f(x)(z))(rest)
    }

  let sum(xs: list(int)): int =
    match xs with
    { nil => 0
    ; cons(x)(rest) => x + sum(rest)
    }

  let head{a}(xs: list(a)): Option.option(a) =
    match xs with
    { nil => Option.none
    ; cons(x)(rest) => Option.some(x)
    }

  --- As long as the shorter of the two lists
  let zip{a}{b}(xs: list(a))(ys: list(b)): list(Tuple.tuple(a)(b)) =
    match xs with
    { nil => nil
    ; cons(x)(xs') =>
        match ys with
        { nil => nil
        ; cons(y)(ys') =>
            cons(Tuple.mk_tuple(x)(y))(zip(xs')(ys'))
        }
    }
end
