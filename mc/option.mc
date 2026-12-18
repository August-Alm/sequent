--- Optional values. With return and bind, do Option { .. } is a
--- computation that ends with none at the first step that gives none.
module Option = struct

  data t: type -> type where
    { none: {a} t(a)
    ; some: {a} a -> t(a)
    }

  let return{a}(x: a): t(a) = some{a}(x)

  let get_or{a}(d: a)(o: t(a)): a =
    match o with
    { none => d
    ; some(x) => x
    }

  let map{a}{b}(f: a -> b)(o: t(a)): t(b) =
    match o with
    { none => none
    ; some(x) => some(f(x))
    }

  let bind{a}{b}(o: t(a))(f: a -> t(b)): t(b) =
    match o with
    { none => none
    ; some(x) => f(x)
    }

  let is_none{a}(o: t(a)): bool =
    match o with
    { none => true
    ; some(x) => false
    }

  let is_some{a}(o: t(a)): bool =
    match o with
    { none => false
    ; some(x) => true
    }

end
