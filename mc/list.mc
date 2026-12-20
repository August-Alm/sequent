--- Lists. Needs Option and Tuple.
module List = struct
  data t: type -> type where
    { nil: {a} t(a)
    ; cons: {a} a -> t(a) -> t(a)
    }

  let length{a}(xs: t(a)): int =
    match xs with
    { nil => 0
    ; cons(x)(rest) => 1 + length(rest)
    }

  let append{a}(xs: t(a))(ys: t(a)): t(a) =
    match xs with
    { nil => ys
    ; cons(x)(rest) => cons(x)(append(rest)(ys))
    }

  --- The elements of xs in reverse order, before those of acc
  let rev_onto{a}(xs: t(a))(acc: t(a)): t(a) =
    match xs with
    { nil => acc
    ; cons(x)(rest) => rev_onto(rest)(cons(x)(acc))
    }

  let reverse{a}(xs: t(a)): t(a) =
    rev_onto(xs)(nil)

  let map{a}{b}(f: a -> b)(xs: t(a)): t(b) =
    match xs with
    { nil => nil
    ; cons(x)(rest) => cons(f(x))(map(f)(rest))
    }

  let foldr{a}{b}(f: a -> b -> b)(z: b)(xs: t(a)): b =
    match xs with
    { nil => z
    ; cons(x)(rest) => f(x)(foldr(f)(z)(rest))
    }

  let foldl{a}{b}(f: a -> b -> b)(z: b)(xs: t(a)): b =
    match xs with
    { nil => z
    ; cons(x)(rest) => foldl(f)(f(x)(z))(rest)
    }

  let sum(xs: t(int)): int =
    foldl(fun (x: int)(y: int) => x + y)(0)(xs)

  let sum_by{a}(f: a -> int)(xs: t(a)): int =
    foldl(fun (x: a)(y: int) => f(x) + y)(0)(xs)

  let head{a}(xs: t(a)): Option.t(a) =
    match xs with
    { nil => Option.none
    ; cons(x)(rest) => Option.some(x)
    }

  --- As long as the shorter of the two ts
  let zip{a}{b}(xs: t(a))(ys: t(b)): t(Tuple.t(a)(b)) =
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
