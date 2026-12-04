--- Optional values
module Option = struct
  data option: type -> type where
    { none: {a} option(a)
    ; some: {a} a -> option(a)
    }

  let get_or{a}(d: a)(o: option(a)): a =
    match o with
    { none{_} => d
    ; some{_}(x) => x
    }

  let map{a}{b}(f: a -> b)(o: option(a)): option(b) =
    match o with
    { none{_} => none{b}
    ; some{_}(x) => some{b}(f(x))
    }

  let bind{a}{b}(o: option(a))(f: a -> option(b)): option(b) =
    match o with
    { none{_} => none{b}
    ; some{_}(x) => f(x)
    }

  --- 1 if there is a value, 0 if not
  let is_some{a}(o: option(a)): int =
    match o with
    { none{_} => 0
    ; some{_}(x) => 1
    }
end
