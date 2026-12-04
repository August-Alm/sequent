--- Lists whose type says how long they are. Needs Nat and List.
module Vec = struct
  data vec: type -> Nat.nat -> type where
    { nil: {a} vec(a)(Nat.zero)
    ; cons: {a}{n: Nat.nat} a -> vec(a)(n) -> vec(a)(Nat.succ(n))
    }

  let head{a}{n: Nat.nat}(v: vec(a)(Nat.succ(n))): a =
    match v with
    { cons{_}{_}(x)(rest) => x
    }

  let tail{a}{n: Nat.nat}(v: vec(a)(Nat.succ(n))): vec(a)(n) =
    match v with
    { cons{_}{_}(x)(rest) => rest
    }

  let append{a}{m: Nat.nat}{n: Nat.nat}(xs: vec(a)(m))(ys: vec(a)(n)): vec(a)(Nat.add(m)(n)) =
    match xs with
    { nil{_} => ys
    ; cons{_}{k}(x)(rest) => cons{a}{Nat.add(k)(n)}(x)(append{a}{k}{n}(rest)(ys))
    }

  let map{a}{b}{n: Nat.nat}(f: a -> b)(v: vec(a)(n)): vec(b)(n) =
    match v with
    { nil{_} => nil{b}
    ; cons{_}{k}(x)(rest) => cons{b}{k}(f(x))(map{a}{b}{k}(f)(rest))
    }

  let length{a}{n: Nat.nat}(v: vec(a)(n)): int =
    match v with
    { nil{_} => 0
    ; cons{_}{k}(x)(rest) => 1 + length{a}{k}(rest)
    }

  let to_list{a}{n: Nat.nat}(v: vec(a)(n)): List.list(a) =
    match v with
    { nil{_} => List.nil{a}
    ; cons{_}{k}(x)(rest) => List.cons{a}(x)(to_list{a}{k}(rest))
    }
end
