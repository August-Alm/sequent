--- Result values. With return and bind, do Result { .. } is a
--- computation that ends with an error at the first step that
--- returns one.
module Result = struct

  data lin t: type -> type -> type where
  { ok: {lin e}{a} a -> t(e)(a)
  ; error: {lin e}{a} e -> t(e)(a)
  }

  let return{e}{a}(x: a): t(e)(a) = ok(x)

  let map{e}{a}{b}(f: a -> b)(r: t(e)(a)): t(e)(b) =
    match r with
    { ok(x) => ok(f(x))
    ; error(m) => error(m)
    }

  let bind{e}{a}{b}(r: t(e)(a))(f: a -> t(e)(b)): t(e)(b) =
    match r with
    { ok(x) => f(x)
    ; error(m) => error(m)
    }

  let map_error{e1}{e2}{a}(f: e1 -> e2)(r: t(e1)(a)): t(e2)(a) =
    match r with
    { ok(x) => ok(x)
    ; error(m) => error(f(m))
    }

  let get_or{e}{a}(y: a)(r: t(e)(a)): a =
    match r with
    { ok(x) => x
    ; error(m) => y
    }
  
end