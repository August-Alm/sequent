--- Optional values. With return and bind, do Option { .. } is a
--- computation that ends with none at the first step that gives none.
module Option = struct

  data option: type -> type where
    { none: {a} option(a)
    ; some: {a} a -> option(a)
    }

  let return{a}(x: a): option(a) = some{a}(x)

  let get_or{a}(d: a)(o: option(a)): a =
    match o with
    { none => d
    ; some(x) => x
    }

  let map{a}{b}(f: a -> b)(o: option(a)): option(b) =
    match o with
    { none => none
    ; some(x) => some(f(x))
    }

  let bind{a}{b}(o: option(a))(f: a -> option(b)): option(b) =
    match o with
    { none => none
    ; some(x) => f(x)
    }

  let is_none{a}(o: option(a)): bool =
    match o with
    { none => true
    ; some(x) => false
    }

  let is_some{a}(o: option(a)): bool =
    match o with
    { none => false
    ; some(x) => true
    }

end
