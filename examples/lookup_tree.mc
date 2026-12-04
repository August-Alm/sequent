data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

data option: type -> type where
  { some: {a} a -> option(a)
  ; none: {a} option(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

code lin stream: type where
  { uncons: stream -> tuple(dest(tree))(option(stream))
  }

let singleton(d: dest(tree)): stream =
  new stream
  { uncons => mk_tuple{dest(tree)}{option(stream)}(d)(none{stream})
  }

let append(d: dest(tree))(ds: stream): stream =
  new stream
  { uncons => mk_tuple{dest(tree)}{option(stream)}(d)(some{stream}(ds))
  }

let iter(f: dest(tree) -> unit)(ds: stream): unit =
  match uncons(ds) with
  { mk_tuple{_}{_}(d)(rest) =>
      let _ = f(d) in
      match rest with
      { some{_}(ds) => iter(f)(ds)
      ; none{_} => ()
      }
  }

let create_dps(i: int)(n: int)(ds: stream): unit =
  if(i / n == 0) then
    match uncons(ds) with
    { mk_tuple{_}{_}(d)(rest) =>
        let (dl, dr) = d @ node in
        match rest with
        { some{_}(ds) => create_dps(i + 1)(n)(append(dl)(append(dr)(ds)))
        ; none{_} => create_dps(i + 1)(n)(append(dl)(singleton(dr)))
        }
    }
  else
    let v = leaf(n) in
    iter(fun d => fill(d)(v))(ds)

let create(i: int)(n: int): tree =
  let r =
    update alloc{tree}() with
    { (d) => create_dps(i)(n)(singleton(d))
    }
  in finalize(r)

let sum(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(r) => sum(l) + sum(r)
  }

let main: int =
  sum(create(0)(3))
