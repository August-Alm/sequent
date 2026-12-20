--- Linear streams: a stream is read once, which gives its first element
--- and the rest, if there is one. Needs Tuple, Option and List.
module Stream = struct

  code lin t: type -> type where
    { read: {lin a} t(a) -> Tuple.t(a)(Option.t(t(a)))
    }

  let single{lin a}(x: a): t(a) =
    new t(a) { read => Tuple.mk_tuple(x)(Option.none) }

  let cons{lin a}(x: a)(s: t(a)): t(a) =
    new t(a) { read => Tuple.mk_tuple(x)(Option.some(s)) }

  --- The elements that step gives, state by state, until it gives no
  --- next state. A step is made when its element is read.
  let unfold{lin a}{lin c}(step: c -> Tuple.t(a)(Option.t(c)))(state: c)
      : t(a) =
    new t(a)
      { read =>
          let (x, next) = step(state) in
          match next with
          { Option.none => Tuple.mk_tuple(x)(Option.none)
          ; Option.some(state') =>
              Tuple.mk_tuple(x)(Option.some(unfold(step)(state')))
          }
      }

  --- The elements of s, and then those of r
  let append{lin a}(s: t(a))(r: t(a)): t(a) =
    new t(a)
      { read =>
          let (x, rest) = read(s) in
          match rest with
          { Option.none => Tuple.mk_tuple(x)(Option.some(r))
          ; Option.some(s') => Tuple.mk_tuple(x)(Option.some(append(s')(r)))
          }
      }

  --- f of an element is made when it is read
  let map{lin a}{lin b}(f: a -> b)(s: t(a)): t(b) =
    new t(b)
      { read =>
          let (x, rest) = read(s) in
          match rest with
          { Option.none => Tuple.mk_tuple(f(x))(Option.none)
          ; Option.some(s') => Tuple.mk_tuple(f(x))(Option.some(map(f)(s')))
          }
      }

  --- f(xn)(... f(x2)(f(x1)(z)))
  let foldl{lin a}{lin b}(f: a -> b -> b)(z: b)(s: t(a)): b =
    let (x, rest) = read(s) in
    match rest with
    { Option.none => f(x)(z)
    ; Option.some(s') => foldl(f)(f(x)(z))(s')
    }

  --- f(x1)(f(x2)(... f(xn)(z)))
  let foldr{lin a}{lin b}(f: a -> b -> b)(z: b)(s: t(a)): b =
    let (x, rest) = read(s) in
    match rest with
    { Option.none => f(x)(z)
    ; Option.some(s') => f(x)(foldr(f)(z)(s'))
    }

  let sum(s: t(int)): int =
    foldl(fun (x: int)(y: int) => x + y)(0)(s)

  let sum_by_loop{lin a}(acc: int)(f: a -> int)(s: t(a)): int =
    let (x, rest) = read(s) in
    match rest with
    { Option.none => f(x) + acc
    ; Option.some(s') => sum_by_loop(f(x) + acc)(f)(s')
    }

  let sum_by{lin a}(f: a -> int)(s: t(a)): int =
    sum_by_loop(0)(f)(s)

  let length{a}(s: t(a)): int =
    foldl(fun(x: a)(n: int) => n + 1)(0)(s)

  let to_list{lin a}(s: t(a)): List.t(a) =
    let (x, rest) = read(s) in
    match rest with
    { Option.none => List.cons(x)(List.nil)
    ; Option.some(s') => List.cons(x)(to_list(s'))
    }

  --- None for a list without elements: a stream has one at least
  let of_list{lin a}(xs: List.t(a)): Option.t(t(a)) =
    match xs with
    { List.nil => Option.none
    ; List.cons(x)(rest) =>
        Option.some(new t(a) { read => Tuple.mk_tuple(x)(of_list(rest)) })
    }

end