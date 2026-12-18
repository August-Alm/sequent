--- Lists whose type says how long they are. Needs Nat and List.
module Vec = struct
  data t: type -> Nat.t -> type where
    { nil: {a} t(a)(Nat.zero)
    ; cons: {a}{n: Nat.t} a -> t(a)(n) -> t(a)(Nat.succ(n))
    }

  let head{a}{n: Nat.t}(v: t(a)(Nat.succ(n))): a =
    match v with
    { cons{_}{_}(x)(rest) => x
    }

  let tail{a}{n: Nat.t}(v: t(a)(Nat.succ(n))): t(a)(n) =
    match v with
    { cons{_}{_}(x)(rest) => rest
    }

  let append{a}{m: Nat.t}{n: Nat.t}(xs: t(a)(m))(ys: t(a)(n)): t(a)(Nat.add(m)(n)) =
    match xs with
    { nil{_} => ys
    ; cons{_}{k}(x)(rest) => cons{a}{Nat.add(k)(n)}(x)(append{a}{k}{n}(rest)(ys))
    }

  let map{a}{b}{n: Nat.t}(f: a -> b)(v: t(a)(n)): t(b)(n) =
    match v with
    { nil{_} => nil{b}
    ; cons{_}{k}(x)(rest) => cons{b}{k}(f(x))(map{a}{b}{k}(f)(rest))
    }

  let length{a}{n: Nat.t}(v: t(a)(n)): int =
    match v with
    { nil{_} => 0
    ; cons{_}{k}(x)(rest) => 1 + length{a}{k}(rest)
    }

  let to_list{a}{n: Nat.t}(v: t(a)(n)): List.t(a) =
    match v with
    { nil{_} => List.nil{a}
    ; cons{_}{k}(x)(rest) => List.cons{a}(x)(to_list{a}{k}(rest))
    }
end
