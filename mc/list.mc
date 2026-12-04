--- Lists. Needs Option and Tuple.
module List = struct
  data list: type -> type where
    { nil: {a} list(a)
    ; cons: {a} a -> list(a) -> list(a)
    }

  let length{a}(xs: list(a)): int =
    match xs with
    { nil{_} => 0
    ; cons{_}(x)(rest) => 1 + length{a}(rest)
    }

  let append{a}(xs: list(a))(ys: list(a)): list(a) =
    match xs with
    { nil{_} => ys
    ; cons{_}(x)(rest) => cons{a}(x)(append{a}(rest)(ys))
    }

  --- The elements of xs in reverse order, before those of acc
  let rev_onto{a}(xs: list(a))(acc: list(a)): list(a) =
    match xs with
    { nil{_} => acc
    ; cons{_}(x)(rest) => rev_onto{a}(rest)(cons{a}(x)(acc))
    }

  let reverse{a}(xs: list(a)): list(a) =
    rev_onto{a}(xs)(nil{a})

  let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
    match xs with
    { nil{_} => nil{b}
    ; cons{_}(x)(rest) => cons{b}(f(x))(map{a}{b}(f)(rest))
    }

  --- f(x1)(f(x2)(... f(xn)(z)))
  let fold{a}{b}(f: a -> b -> b)(z: b)(xs: list(a)): b =
    match xs with
    { nil{_} => z
    ; cons{_}(x)(rest) => f(x)(fold{a}{b}(f)(z)(rest))
    }

  let sum(xs: list(int)): int =
    match xs with
    { nil{_} => 0
    ; cons{_}(x)(rest) => x + sum(rest)
    }

  let head{a}(xs: list(a)): Option.option(a) =
    match xs with
    { nil{_} => Option.none{a}
    ; cons{_}(x)(rest) => Option.some{a}(x)
    }

  --- As long as the shorter of the two lists
  let zip{a}{b}(xs: list(a))(ys: list(b)): list(Tuple.tuple(a)(b)) =
    match xs with
    { nil{_} => nil{Tuple.tuple(a)(b)}
    ; cons{_}(x)(xs') =>
        match ys with
        { nil{_} => nil{Tuple.tuple(a)(b)}
        ; cons{_}(y)(ys') =>
            cons{Tuple.tuple(a)(b)}(Tuple.mk_tuple{a}{b}(x)(y))(zip{a}{b}(xs')(ys'))
        }
    }
end
