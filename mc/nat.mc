--- Natural numbers. add and mul can be called in types.
module Nat = struct
  data nat: type where
    { zero: nat
    ; succ: nat -> nat
    }

  let add(m: nat)(n: nat): nat =
    match m with
    { zero => n
    ; succ(k) => succ(add(k)(n))
    }

  let mul(m: nat)(n: nat): nat =
    match m with
    { zero => zero
    ; succ(k) => add(n)(mul(k)(n))
    }

  let pred(n: nat): nat =
    match n with
    { zero => zero
    ; succ(k) => k
    }

  let to_int(n: nat): int =
    match n with
    { zero => 0
    ; succ(k) => 1 + to_int(k)
    }

  --- For n >= 0
  let of_int(n: int): nat =
    if(n == 0) then zero else succ(of_int(n - 1))
end
