(**
  Test suite for the full compilation pipeline.
  
  This test file:
  1. Parses surface syntax strings using Lang.Parse
  2. Desugars to Melcore using Desugar
  3. Type-checks in Melcore using Melcore.Terms
  4. Encodes to Core using Encode
  5. Type-checks in Core using Core.Terms
  6. Runs Monomorphize to generate monomorphic definitions
  7. Focuses to Focused IR
  8. Type-checks in Focused using Focused.Terms
  9. Linearizes to Axil using Linearize
  10. Type-checks in Axil using Axil.Terms
  11. Compiles to Aarch64 assembly
  12. Evaluates using the Aarch64 abstract machine
  
  All test inputs contain a monomorphic "main" function that returns an int.
*)

open Test_runner

(* ========================================================================= *)
(* Test Cases                                                                *)
(* ========================================================================= *)

let () =
  print_endline "\n╔══════════════════════════════════════════════════════════════╗";
  print_endline "║              FULL PIPELINE TEST SUITE                        ║";
  print_endline "╚══════════════════════════════════════════════════════════════╝\n";

  (* Test 1: Simple literal return *)
  run_test
    ~name:"Simple literal return"
    ~expected:42
    {|
let main: int = 42
    |};

  (* Test 2: Simple arithmetic *)
  run_test
    ~name:"Simple addition"
    ~expected:7
    {|
let main: int = 3 + 4
    |};

  (* Test 3: Nested arithmetic *)
  run_test
    ~name:"Nested arithmetic"
    ~expected:10
    {|
let main: int = (2 + 3) + (1 + 4)
    |};

  (* Test 4: Subtraction *)
  run_test
    ~name:"Subtraction"
    ~expected:5
    {|
let main: int = 10 - 5
    |};

  (* Test 5: Mixed arithmetic *)
  run_test
    ~name:"Mixed arithmetic"
    ~expected:8
    {|
let main: int = (10 + 5) - 7
    |};

  (* Test 6: If - the condition holds *)
  run_test
    ~name:"If true case"
    ~expected:1
    {|
let main: int = if(0 == 0) then 1 else 2
    |};

  (* Test 7: If - the condition does not hold *)
  run_test
    ~name:"If false case"
    ~expected:2
    {|
let main: int = if(5 == 0) then 1 else 2
    |};

  (* Test 8: Let binding *)
  run_test
    ~name:"Let binding"
    ~expected:10
    {|
let main: int =
  let x = 4 in
  let y: int = 6 in
  x + y
    |};

  (* Test 9: Function application *)
  run_test
    ~name:"Function application"
    ~expected:15
    {|
let double(x: int): int = x + x

let apply(h: (int -> int) -> int): int = h(double)

let add3(x: int)(y: int)(z: int): int = x + y + z

let main(): int =
  let f = add3(1) in
  apply(fun(g: int -> int) => g(2)) + f(2)(3) + double(2) + 1
    |};

  (* Test 10: Recursive function - simple countdown *)
  run_test
    ~name:"Recursive countdown"
    ~expected:0
    {|
let countdown(n: int): int =
  if(n == 0) then 0 else countdown(n - 1)

let main(): int = countdown(5)
    |};

  (* Test 11: Recursive sum *)
  run_test
    ~print_asm:true
    ~name:"Recursive sum"
    ~expected:15
    {|
let sum(n: int): int =
  if(n == 0) then 0 else n + sum(n - 1)

let main(): int = sum(5)
    |};

  (* Test 12: The primitive type bool *)
  run_test
    ~name:"Bool type"
    ~expected:1
    {|
let bool_to_int(b: bool): int =
  if(b) then 1 else 0

let main(): int = bool_to_int(true)
    |};

  (* Test 13: Bool negation *)
  run_test
    ~name:"Bool negation"
    ~expected:0
    {|
let bool_to_int(b: bool): int =
  if(b) then 1 else 0

let main: int = bool_to_int(not(true))
    |};

  (* Test 14: Option type - none case *)
  run_test
    ~name:"Option none"
    ~expected:0
    {|
data option: type -> type where
  { none: {a: type} option(a)
  ; some: {a: type} a -> option(a)
  }

let get_or_zero(opt: option(int)): int =
  match opt with
  { none{_} => 0
  ; some{_}(x) => x
  }

let main: int = get_or_zero(none{int})
    |};

  (* Test 15: Option type - some case *)
  run_test
    ~name:"Option some"
    ~expected:42
    {|
data option: type -> type where
  { none: {a: type} option(a)
  ; some: {a: type} a -> option(a)
  }

let get_or_zero(opt: option(int)): int =
  match opt with
  { none{_} => 0
  ; some{_}(x) => x
  }

let main: int = get_or_zero(some{int}(42))
    |};

  (* Test 16: Pair type *)
  run_test
    ~name:"Pair type"
    ~expected:6
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let fst{a}{b}(p: pair(a)(b)): a =
  match p with
  { mk_pair{_}{_}(x)(y) => x
  }

let snd{a}{b}(p: pair(a)(b)): b =
  match p with
  { mk_pair{_}{_}(x)(y) => y
  }

let main: int =
  let p = mk_pair{int}{int}(1)(2) in
  let q = mk_pair{int}{int}(3)(5) in
  fst{int}{int}(p) + snd{int}{int}(q)
    |};
  
  (* Test 17: Fibonacci *)
  run_test
    ~name:"Fibonacci"
    ~expected:5
    {|
let fib(n: int): int =
  if(n == 0) then 0 else if(n - 1 == 0) then 1
  else fib(n - 1) + fib(n - 2)

let main: int = fib(5)
    |};


  (* Test 18: Optimized closures *)
  run_test
    ~name:"Optimized closures"
    ~expected:42
    {|
let main: int =
  let a = 41 in
  let f = fun(x: int) => x + 1 in
  f(a)
    |};

  (* Test 19: Higher rank polymorphism *)
  run_test
    ~name:"Higher-rank polymorphism"
    ~expected:5
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data enum: type where
  { A: enum
  ; B: enum
  }

let map_mk_tuple{a}{b}(f: {c} c -> c)(x: a)(y: b): tuple(a)(b) =
  mk_tuple{a}{b}(f{a}(x))(f{b}(y))

let forward{a}{b}(f: {c} c -> c)(x: a)(y: b): tuple(a)(b) =
  map_mk_tuple{a}{b}(f)(x)(y)

let id{a}(x: a): a = x

let main: int =
  let t = forward{int}{enum}(id)(5)(B) in
  match t with
  { mk_tuple{_}{_}(x)(y) =>
      match y with
      { A => 0
      ; B => x
      }
  }
    |};

  (* Test 20: Higher rank polymorphism with anonymous *)
  run_test
    ~name:"Higher-rank polymorphism with anonymous"
    ~expected:5
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data enum: type where
  { A: enum
  ; B: enum
  }

let map_mk_tuple{a}{b}(f: {c} c -> c)(x: a)(y: b): tuple(a)(b) =
  mk_tuple{a}{b}(f{a}(x))(f{b}(y))

let twice(g: {c} c -> c)(x: int): int = g{int}(g{int}(x))

let id{a}(x: a): a = x

let main: int =
  let f = fun{c}(z: c) => z in
  let t = map_mk_tuple{int}{enum}(f)(5)(B) in
  match t with
  { mk_tuple{_}{_}(x)(y) =>
      match y with
      { A => 0
      ; B => twice(id)(twice(fun{c}(w: c) => w)(x))
      }
  }
    |};

  (* Test 21: Complex types *)
  run_test
    ~name:"Complex types with multiple features"
    ~expected:10
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

code stream: type -> type where
  { state: {a} stream(a) -> a
  ; next: {a} stream(a) -> option(stream(a))
  }

code algebra: type -> type -> type where
  { nil: {b}{c} algebra(b)(c) -> c
  ; cons: {b}{c} algebra(b)(c) -> b -> c -> c
  }

code foldable: type -> type where
  { fold: {d}{r} foldable(d) -> algebra(d)(r) -> r
  }

let ints_from(i: int): stream(int) =
  new { state => i
      ; next => some{stream(int)}(ints_from(i + 1))
      }

let nats: stream(int) = ints_from(0)

let take{e}(s: stream(e))(n: int): foldable(e) =
  new foldable(e)
  { fold{e}{t}(alg) =>
      if(n == 0) then
        nil{e}{t}(alg)
      else
        match next{e}(s) with
        { none{_} => nil{e}{t}(alg)
        ; some{_}(s') =>
            let rest = take{e}(s')(n - 1) in
            let folded_rest = fold{e}{t}(rest)(alg) in
            cons{e}{t}(alg)(state{e}(s))(folded_rest)
        }
  }

let sum(l: foldable(int)): int =
  let alg =
    new algebra(int)(int)
    { nil => 0
    ; cons(h)(t) => h + t
    } in
  fold{int}{int}(l)(alg)

let main: int =
  let tetractys = take{int}(nats)(5) in
  sum(tetractys)
    |};

  (* Test 22: Data kind (vectors) *)
  run_test
    ~name:"Data kind (vectors)"
    ~expected:3
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let length{a}{k: nat}(v: vec(a)(k)): int =
  match v with
  { nil{_} => 0
  ; cons{_}{n}(x)(xs) => 1 + length{a}{n}(xs)
  }

let first{a}{k: nat}(v: vec(a)(succ(k))): a =
  match v with
  { cons{_}{_}(x)(xs) => x
  }

let never_used{a}{k: nat}(v: vec(a)(k)): vec(a)(k) = v

let main: int =
  let v0 = cons{int}{zero}(0)(nil{int}) in
  let v1 = cons{int}{succ(zero)}(1)(v0) in
  let v2 = cons{int}{succ(succ(zero))}(2)(v1) in
  length{int}{succ(succ(succ(zero)))}(v2) + first{int}{succ(succ(zero))}(v2) - 2
    |};

  (* Test 23: List length *)
  run_test
    ~name:"List length (for comparison with vectors)"
    ~expected:3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let length{a}(xs: list(a)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(xs) => 1 + length{a}(xs)
  }

let main: int =
  let l0 = cons{int}(0)(nil{int}) in
  let l1 = cons{int}(1)(l0) in
  let l2 = cons{int}(2)(l1) in
  length{int}(l2)
  |};

  (* Test 24: GADT codata *)
  run_test
    ~name:"GADT codata (streams of even/odd numbers)"
    ~expected:8
    {|
data message: type where
  { hello: message
  ; this_is_your_key: int -> message
  }

data socket_state: type where
  { raw: socket_state
  ; bound: socket_state
  ; live: socket_state
  }

code socket: socket_state -> type where
  { bind: socket(raw) -> int -> socket(bound)
  ; connect: socket(bound) -> socket(live)
  ; send: socket(live) -> message -> unit
  ; receive: socket(live) -> message
  ; close: socket(live) -> unit
  }

let main: int =
  let s =
    new socket(raw)
    { bind(port) =>
        new
        { connect =>
            new
            { send(msg) => ()
            ; receive => this_is_your_key(8)
            ; close => ()
            }
        }
    }
  in
  let answer = receive(connect(bind(s)(8080))) in
  match answer with
  { hello => 0
  ; this_is_your_key(k) => k
  }
    |};

  (* Test 25: Singleton types *)
  run_test
    ~name:"Singleton types"
    ~expected:3
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data single_nat: nat -> type where
  { single_zero: single_nat(zero)
  ; single_succ: {n: nat} single_nat(n) -> single_nat(succ(n))
  }

let to_nat{n: nat}(k: single_nat(n)): nat =
  match k with
  { single_zero => zero
  ; single_succ{m}(k') => succ(to_nat{m}(k'))
  }

let to_int{n: nat}(k: single_nat(n)): int =
  match k with
  { single_zero => 0
  ; single_succ{m}(k') => 1 + to_int{m}(k')
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let replicate{a}{n: nat}(x: a)(k: single_nat(n)): vec(a)(n) =
  let y = x in
  match k with
  { single_zero => nil{a}
  ; single_succ{m}(k') => cons{a}{m}(y)(replicate{a}{m}(y)(k'))
  }

--- The type of the match depends on n, so the let needs its annotation.
let length{a}{n: nat}(v: vec(a)(n)): single_nat(n) =
  let len: single_nat(n) =
    match v with
    { nil{_} => single_zero
    ; cons{_}{m}(x)(xs) => single_succ{m}(length{a}{m}(xs))
    } in
  len

--- Checking this compiles; note irrelevant match not needed.
let head{a}{n: nat}(v: vec(a)(succ(n))): a =
  match v with
  { cons{_}{k}(x)(xs) => x
  }

let main: int =
  let n3_single =
    single_succ{succ(succ(zero))}
      (single_succ{succ(zero)}
        (single_succ{zero}(single_zero))) in
  let v = replicate{int}{succ(succ(succ(zero)))}(42)(n3_single) in
  let l = length{int}{succ(succ(succ(zero)))}(v) in
  let h = head{int}{succ(succ(zero))}(v) in
  to_int{succ(succ(succ(zero)))}(l)
  |};

  (* Test 26: Tree lookup *)
  run_test
    ~name:"Tree lookup with optimized closures"
    ~expected:10
    {|
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

let create(i: int)(n: int): tree =
  if(i / n == 0) then
    let t = create(i + 1)(n) in
    node(t)(t)
  else
    leaf(n)

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(create(0)(10))
    |};

  (* Test 27: Recursively defined stream *)
  run_test
    ~name:"Recursively defined stream"
    ~expected:10
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

code stream: type -> type where
  { state: {a} stream(a) -> a
  ; next: {a} stream(a) -> option(stream(a))
  }

let repeat(x: int): stream(int) =
  new stream(int)
  { state => x
  ; next => some{stream(int)}(repeat(x))
  }

let item{a}(n: int)(s: stream(a)): option(a) =
  if(n == 0) then
    some{a}(state{a}(s))
  else
    match next{a}(s) with
    { none{_} => none{a}
    ; some{_}(s') => item{a}(n - 1)(s')
    }

let main: int =
  let tens = repeat(10) in
  match item{int}(13)(tens) with
  { none{_} => 0
  ; some{_}(x) => x
  }
    |};

  (* Test 28: Destinations parsing *)
  run_test
    ~name: "Destinations parsing"
    ~expected: 3
    {|
let test_alloc{a}(): lack(a)(dest(a)) =
  alloc{a}()

let test_fill(d: dest(int))(v: int): unit =
  fill(d)(v)

let test_finalize(x: lack(int)(unit)): int =
  finalize(x)

let main: int =
  3
    |};

  (* Test 29: Destination-passing list map *)
  run_test
    ~name: "Destination-passing list map"
    ~expected: 9
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let map_dsp{a}{b}(f: a -> b)(xs: list(a))(ds: dest(list(b))): unit =
  match xs with
  { nil{_} => fill(ds)(nil{b})
  ; cons{_}(x)(xs) =>
      let (d, ds) = ds @ cons{b} in
      let _ = fill(d)(f(x)) in
      map_dsp{a}{b}(f)(xs)(ds)
  }

let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
  let init = alloc{list(b)}() in
  let r = update init with { (ds) => map_dsp{a}{b}(f)(xs)(ds) } in
  finalize(r)

let foldl{a}{b}(f: b -> a -> a)(init: a)(ys: list(b)): a =
  match ys with
  { nil{b} => init
  ; cons{b}(y)(ys) => foldl{a}{b}(f)(f(y)(init))(ys)
  }

let xs(n: int): list(int) =
  cons{int}(n)(cons{int}(n)(nil{int}))

let main: int =
  let xs = xs(2) in
  let f = fun(x: int) => x + 1 in
  let ys = map{int}{int}(f)(xs) in
  let g = fun(i: int)(y: int) => i * y in
  foldl{int}{int}(g)(1)(ys)
|};

  (* Test 30: Simple DSP test - check list structure *)
  run_test
    ~name: "DSP list second element"
    ~expected: 3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let map_dsp{a}{b}(f: a -> b)(xs: list(a))(ds: dest(list(b))): unit =
  match xs with
  { nil{_} => fill(ds)(nil{b})
  ; cons{_}(x)(xs) =>
      let (d, ds) = ds @ cons{b} in
      let _ = fill(d)(f(x)) in
      map_dsp{a}{b}(f)(xs)(ds)
  }

let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
  let init = alloc{list(b)}() in
  let r = update init with { (ds) => map_dsp{a}{b}(f)(xs)(ds) } in
  finalize(r)

let xs(n: int): list(int) =
  cons{int}(n)(cons{int}(n)(nil{int}))

let main: int =
  let xs = xs(2) in
  let f = fun(x: int) => x + 1 in
  let ys = map{int}{int}(f)(xs) in
  match ys with
  { nil{_} => 0
  ; cons{_}(x)(xs) =>
      match xs with
      { nil{_} => 100
      ; cons{_}(y)(ys) => y
      }
  }
|};

  (* Test 31: DSP build two-element list directly *)
  run_test
    ~name: "DSP direct two-element list"
    ~expected: 2
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let build_two{a}(x: a)(y: a)(ds: dest(list(a))): unit =
  let (d1, ds1) = ds @ cons{a} in
  let _ = fill(d1)(x) in
  let (d2, ds2) = ds1 @ cons{a} in
  let _ = fill(d2)(y) in
  fill(ds2)(nil{a})

let make_two{a}(x: a)(y: a): list(a) =
  let init = alloc{list(a)}() in
  let r = update init with { (ds) => build_two{a}(x)(y)(ds) } in
  finalize(r)

let main: int =
  let xs = make_two{int}(1)(2) in
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(xs) =>
      match xs with
      { nil{_} => 100
      ; cons{_}(y)(ys) => y
      }
  }
|};
  
  (* Test 32: Tree lookup without DSP - passes *)
  run_test
    ~name: "Tree lookup no DSP"
    ~expected: 5
    {|
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(leaf(5))
  |};

  (* Test 33: Simple unfold at root - tests CUnfold alone *)
  run_test
    ~name: "Simple unfold DSP"
    ~expected: 42
    {|
data pair: type where
  { mkpair: int -> int -> pair
  }

let build_pair_dsp(x: int)(y: int)(d: dest(pair)): unit =
  let (d1, d2) = d @ mkpair in
  let _ = fill(d1)(x) in
  fill(d2)(y)

let make_pair(x: int)(y: int): pair =
  let init = alloc{pair}() in
  let r = update init with { (d) => build_pair_dsp(x)(y)(d) } in
  finalize(r)

let main: int =
  match make_pair(42)(10) with
  { mkpair(a)(_) => a
  }
  |};

  (* Test 34: Unfold with two-constructor type - tests tag dispatch *)
  run_test
    ~name: "Unfold two-ctor DSP"
    ~expected: 5
    {|
data maybe: type -> type where
  { nothing: {a} maybe(a)
  ; just: {a} a -> maybe(a)
  }

let make_just_dsp{a}(x: a)(d: dest(maybe(a))): unit =
  let (d1) = d @ just{a} in
  fill(d1)(x)

let make_just{a}(x: a): maybe(a) =
  let init = alloc{maybe(a)}() in
  let r = update init with { (d) => make_just_dsp{a}(x)(d) } in
  finalize(r)

let main: int =
  match make_just{int}(5) with
  { nothing{_} => 0
  ; just{_}(x) => x
  }
  |};

  (* Test 35: Tree lookup with DSP *)
  run_test
    ~name: "Tree DSP recursive"
    ~expected: 5
    {|
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

let create_dsp(i: int)(n: int)(d: dest(tree)): unit =
  if(i / n == 0) then
    let (dl, dr) = d @ node in
    let _ = create_dsp(i + 1)(n)(dl) in
    create_dsp(i + 1)(n)(dr)
  else
    fill(d)(leaf(n))

let create(i: int)(n: int): tree =
  let init = alloc{tree}() in
  let r = update init with { (d) => create_dsp(i)(n)(d) } in
  finalize(r)  

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(create(0)(5))
  |};

  (* Test 36: Difference lists*)
  run_test
    ~name: "Difference lists"
    ~expected: 3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data lin dlist: type -> type where
  { mk: {a} lack(list(a))(dest(list(a))) -> dlist(a)
  }

let mk_empty{a}(_: unit): dlist(a) =
  mk{a}(alloc{list(a)}())

let to_list{a}(xs: dlist(a)): list(a) =
  match xs with
  { mk{a}(z) => finalize(update z with { (d) => fill(d)(nil{a}) })
  }

let append{a}(x: a)(xs: dlist(a)): dlist(a) =
  match xs with
  { mk{a}(z) =>
      let w = update z with
        { (ds) =>
            let (d, ds) = ds @ cons{a} in
            let _ = fill(d)(x) in ds
        }
      in mk{a}(w)
  }

let concat{a}(xs: dlist(a))(ys: dlist(a)): dlist(a) =
  match xs with
  { mk{a}(z) =>
      match ys with
      { mk{a}(w) => mk{a}(compose(z)(w))
      }
  }

let main: int =
  let xs = append{int}(3)(mk_empty{int}()) in
  let ys = append{int}(2)(mk_empty{int}()) in
  let zs = to_list{int}(concat{int}(xs)(ys)) in
  match zs with
  { nil{_} => 0
  ; cons{_}(z)(_) => z
  }
    |};

  (* Test 37: Type synonyms *)
  run_test
    ~name: "Type synonyms"
    ~expected: 3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

type dlist(a: type) = lack(list(a))(dest(list(a)))

let mk_empty{a}(_: unit): dlist(a) =
  alloc{list(a)}()

let append{a}(x: a)(xs: dlist(a)): dlist(a) =
  update xs with { (ds) =>
    let (d, ds) = ds @ cons{a} in
    let _ = fill(d)(x) in ds
  }

let concat{a}(xs: dlist(a))(ys: dlist(a)): dlist(a) =
  compose(xs)(ys)

let to_list{a}(xs: dlist(a)): list(a) =
  finalize(update xs with { (d) => fill(d)(nil{a}) })

let main: int =
  let xs = append{int}(3)(mk_empty{int}()) in
  let ys = append{int}(2)(mk_empty{int}()) in
  let zs = to_list{int}(concat{int}(xs)(ys)) in
  match zs with
  { nil{_} => 0
  ; cons{_}(z)(_) => z
  }
    |};

  (* Test 38: Tree lookup with queues *)
  run_test
    ~name: "Tree lookup with queues"
    ~expected: 3
    {|
--- Option type
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

--- Tuple type
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

--- Lists and difference lists.
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

type dlist(a: type) = lack(list(a))(dest(list(a)))

let mk_empty{lin a}(_: unit): dlist(a) =
  alloc{list(a)}()

let append{lin a}(x: a)(xs: dlist(a)): dlist(a) =
  update xs with { (ds) =>
    let (d, ds) = ds @ cons{a} in
    let _ = fill(d)(x) in ds
  }

let concat{lin a}(xs: dlist(a))(ys: dlist(a)): dlist(a) =
  compose(xs)(ys)

let to_list{lin a}(xs: dlist(a)): list(a) =
  finalize(update xs with { (d) => fill(d)(nil{a}) })

--- Functional (Hood-Melville) queue type.
data lin queue: type -> type where
  { mk_queue: {a} list(a) -> dlist(a) -> queue(a)
  }

let singleton{lin a}(x: a): queue(a) =
  mk_queue{a}(cons{a}(x)(nil{a}))(mk_empty{a}())

let enqueue{lin a}(y: a)(q: queue(a)): queue(a) =
  match q with
  { mk_queue{_}(xs)(ys) =>
      mk_queue{a}(xs)(append{a}(y)(ys))
  }

let dequeue{lin a}(q: queue(a)): option(tuple(a)(queue(a))) =
  match q with
  { mk_queue{_}(xs)(ys) =>
      match xs with
      { nil{_} =>
          match to_list{a}(ys) with
          { nil{_} => none{tuple(a)(queue(a))}
          ; cons{_}(x)(xs) =>
              let q = mk_queue{a}(xs)(mk_empty{a}()) in
              let t = mk_tuple{a}{queue(a)}(x)(q) in
              some{tuple(a)(queue(a))}(t)
          }
      ; cons{_}(x)(xs) =>
          let q = mk_queue{a}(xs)(ys) in
          let t = mk_tuple{a}{queue(a)}(x)(q) in
          some{tuple(a)(queue(a))}(t)
      }
  }

--- Binary tree type.
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

--- Work item: (depth, destination to fill)
type work_item = tuple(int)(dest(tree))

let mk_work_item(i: int)(d: dest(tree)): work_item =
  mk_tuple{int}{dest(tree)}(i)(d)

--- Process a queue of work items, filling destinations breadth-first.
--- This is tail-recursive: no call stack growth.
let process(q: queue(tuple(int)(dest(tree))))(n: int): unit =
  match dequeue{tuple(int)(dest(tree))}(q) with
  { none{_} => ()
  ; some{_}(result) =>
      match result with
      { mk_tuple{_}{_}(item)(q') =>
          match item with
          { mk_tuple{_}{_}(i)(d) =>
              if(i / n == 0) then
                let (dl, dr) = d @ node in
                let q1 = enqueue{tuple(int)(dest(tree))}(mk_work_item(i + 1)(dl))(q') in
                let q2 = enqueue{tuple(int)(dest(tree))}(mk_work_item(i + 1)(dr))(q1) in
                process(q2)(n)
              else
                let _ = fill(d)(leaf(n)) in
                process(q')(n)
          }
      }
  }

let create_bfs(i: int)(n: int)(d: dest(tree)): unit =
  let q = singleton{tuple(int)(dest(tree))}(mk_tuple{int}{dest(tree)}(i)(d)) in
  process(q)(n)

let create(i: int)(n: int): tree =
  let init = alloc{tree}() in
  let r = update init with { (d) => create_bfs(i)(n)(d) } in
  finalize(r)  

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(create(0)(3))
    |};

  (* Test 39: Tree built through a linear stream of destinations.
     The sum tells the intended tree (12) from a single leaf (3). *)
  run_test
    ~name: "Tree with linear stream"
    ~expected: 12
    {|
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
    |};

  (* Test 40: Destination filled twice *)
  run_reject_test
    ~name: "Reject: destination used twice"
    ~code: "E0401" ~line: 2
    {|
let fill_twice(d: dest(int)): unit =
  let _ = fill(d)(1) in
  fill(d)(2)

let main: int = 0
    |};

  (* Test 41: Destination dropped *)
  run_reject_test
    ~name: "Reject: destination never used"
    ~code: "E0402" ~line: 2
    {|
let ignore(d: dest(int)): unit = ()

let main: int = 0
    |};

  (* Test 42: Destination used in one branch only *)
  run_reject_test
    ~name: "Reject: destination not used on every path"
    ~code: "E0401" ~line: 2
    {|
let fill_if(n: int)(d: dest(int)): unit =
  if(n == 0) then fill(d)(1) else ()

let main: int = 0
    |};

  (* Test 43: Sub-destination dropped *)
  run_reject_test
    ~name: "Reject: sub-destination never used"
    ~code: "E0402" ~line: 7
    {|
data pair: type where
  { mkpair: int -> int -> pair
  }

let half(x: int)(d: dest(pair)): unit =
  let (d1, d2) = d @ mkpair in
  fill(d1)(x)

let main: int = 0
    |};

  (* Test 44: A polymorphic function may duplicate its argument *)
  run_reject_test
    ~name: "Reject: unrestricted type parameter instantiated with a linear type"
    ~code: "E0411" ~line: 8
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let dup{a}(x: a): pair(a)(a) = mk_pair{a}{a}(x)(x)

let build(d: dest(int)): pair(dest(int))(dest(int)) = dup{dest(int)}(d)

let main: int = 0
    |};

  (* Test 45: A value consumed by fill is still needed afterwards *)
  run_test
    ~name: "Fill two destinations with the same value"
    ~expected: 14
    {|
data box: type where
  { mk: int -> box
  }

data two: type where
  { mk2: box -> box -> two
  }

data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let fill_both(p: pair(dest(box))(dest(box)))(x: box): unit =
  match p with
  { mk_pair{_}{_}(d1)(d2) =>
      let _ = fill(d1)(x) in
      fill(d2)(x)
  }

let run(n: int): int =
  let r = update alloc{two}() with { (d) =>
      let (d1, d2) = d @ mk2 in
      fill_both(mk_pair{dest(box)}{dest(box)}(d1)(d2))(mk(n))
    } in
  match finalize(r) with
  { mk2(a)(b) =>
      match a with { mk(i) => match b with { mk(j) => i + j } }
  }

let main: int = run(7)
    |};

  (* Test 46: Fill with integer literals *)
  run_test
    ~name: "Fill two destinations with integer literals"
    ~expected: 121
    {|
data ints: type where
  { mk2: int -> int -> ints
  }

data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let fill_both(p: pair(dest(int))(dest(int))): unit =
  match p with
  { mk_pair{_}{_}(d1)(d2) =>
      let _ = fill(d1)(1) in
      fill(d2)(2)
  }

let run(n: int): int =
  let r = update alloc{ints}() with { (d) =>
      let (d1, d2) = d @ mk2 in
      fill_both(mk_pair{dest(int)}{dest(int)}(d1)(d2))
    } in
  match finalize(r) with
  { mk2(i)(j) => n + i + (j * 10)
  }

let main: int = run(100)
    |};

  (* Test 47: A method that does not use the captured destination *)
  run_reject_test
    ~name: "Reject: method drops a captured destination"
    ~code: "E0401" ~line: 7
    {|
code lin cell: type where
  { get: cell -> dest(int)
  ; skip: cell -> unit
  }

let mk_cell(d: dest(int)): cell =
  new cell { get => d; skip => () }

let main: int = 0
    |};

  (* Test 48: An unrestricted object can be observed any number of times *)
  run_reject_test
    ~name: "Reject: destination captured by an unrestricted object"
    ~code: "E0401" ~line: 6
    {|
code cell: type where
  { get: cell -> dest(int)
  }

let mk_cell(d: dest(int)): cell =
  new cell { get => d }

let main: int = 0
    |};

  (* Test 49: A function that captures a destination can be called once *)
  run_test
    ~name: "One-shot function capturing a destination"
    ~expected: 7
    {|
data box: type where
  { mk: int -> box
  }

code lin once: type -> type -> type where
  { call: {a}{b} once(a)(b) -> a -> b
  }

let filler(d: dest(box)): once(box)(unit) =
  new once(box)(unit) { call(v) => fill(d)(v) }

let run(n: int): int =
  let r = update alloc{box}() with { (d) =>
      call{box}{unit}(filler(d))(mk(n))
    } in
  match finalize(r) with
  { mk(i) => i
  }

let main: int = run(7)
    |};

  (* Test 50: A lambda is an unrestricted object *)
  run_reject_test
    ~name: "Reject: destination captured by a lambda"
    ~code: "E0401" ~line: 10
    {|
data box: type where
  { mk: int -> box
  }

let twice(f: box -> unit)(x: int): unit =
  let _ = f(mk(x)) in
  f(mk(x + 1))

let run(d: dest(box))(x: int): unit =
  twice(fun(v: box) => fill(d)(v))(x)

let main: int = 0
    |};

  (* Test 51: A partial application that holds a destination is one-shot *)
  run_reject_test
    ~name: "Reject: destination captured by a partial application"
    ~code: "E0308" ~line: 13
    ~shows: ["expected box -> unit, found box -o unit";
             "note: this is argument 1 of `twice`"]
    {|
data box: type where
  { mk: int -> box
  }

let fill_with(d: dest(box))(v: box): unit = fill(d)(v)

let twice(f: box -> unit)(x: int): unit =
  let _ = f(mk(x)) in
  f(mk(x + 1))

let run(d: dest(box))(x: int): unit =
  twice(fill_with(d))(x)

let main: int = 0
    |};

  (* Test 52: A linear object is observed exactly once *)
  run_reject_test
    ~name: "Reject: linear object observed twice"
    ~code: "E0401" ~line: 10
    {|
data box: type where
  { mk: int -> box
  }

code lin cell: type where
  { get: cell -> dest(box)
  }

let both(c: cell)(x: int): unit =
  let _ = fill(get(c))(mk(x)) in
  fill(get(c))(mk(x + 1))

let main: int = 0
    |};

  (* Test 53: Data that holds a destination has to be declared linear *)
  run_reject_test
    ~name: "Reject: unrestricted data type with a linear field"
    ~code: "E0410" ~line: 2
    ~shows: ["in wrap"; "help: declare it with `data lin`"]
    {|
data wrap: type where
  { w: dest(int) -> wrap
  }

let main: int = 0
    |};

  (* Test 54: Linear data is matched exactly once *)
  run_reject_test
    ~name: "Reject: linear data used twice"
    ~code: "E0401" ~line: 15
    {|
data box: type where
  { mk: int -> box
  }

data lin wrap: type where
  { w: dest(box) -> wrap
  }

let fill_w(p: wrap)(v: box): unit =
  match p with
  { w(d) => fill(d)(v)
  }

let both(p: wrap)(x: int): unit =
  let _ = fill_w(p)(mk(x)) in
  fill_w(p)(mk(x + 1))

let main: int = 0
    |};

  (* Test 55: An incomplete value is linear, like its destination *)
  run_reject_test
    ~name: "Reject: lack used twice"
    ~code: "E0401" ~line: 6
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let dup(z: lack(int)(dest(int))): pair(lack(int)(dest(int)))(lack(int)(dest(int))) =
  mk_pair{lack(int)(dest(int))}{lack(int)(dest(int))}(z)(z)

let main: int = 0
    |};

  (* Test 56: A linear type parameter can be instantiated at any type *)
  run_test
    ~name: "Linear type parameter"
    ~expected: 7
    {|
data box: type where
  { mk: int -> box
  }

let id{lin a}(x: a): a = x

let run(n: int): int =
  let r = update alloc{box}() with { (d) =>
      fill(id{dest(box)}(d))(mk(id{int}(n)))
    } in
  match finalize(r) with
  { mk(i) => i
  }

let main: int = run(7)
    |};

  (* Test 57: Its values are used exactly once *)
  run_reject_test
    ~name: "Reject: value of a linear type parameter used twice"
    ~code: "E0401" ~line: 6
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let dup{lin a}(x: a): pair(a)(a) = mk_pair{a}{a}(x)(x)

let main: int = 0
    |};

  (* Test 58: A value of an erased type can be passed on but not used *)
  run_test
    ~name: "Erased type"
    ~expected: 3
    {|
data era token: type where
  { tok: token
  }

let guarded(t: token)(n: int): int = n

let main: int = guarded(tok)(3)
    |};

  run_reject_test
    ~name: "Reject: value of an erased type used"
    ~code: "E0403" ~line: 6
    {|
data era token: type where
  { tok: token
  }

let leak(t: token): token = t

let main: int = 0
    |};

  (* Test 60: The third use needs a copy of a copy *)
  run_test
    ~name: "Variable consumed by three constructors"
    ~expected: 7
    {|
data box: type where
  { mk: int -> box
  }

data w: type where
  { wrap: box -> w
  }

data three: type where
  { mk3: w -> w -> w -> three
  }

let build(b: box): three =
  let w1 = wrap(b) in
  let w2 = wrap(b) in
  let w3 = wrap(b) in
  mk3(w1)(w2)(w3)

let get(t: three): int =
  match t with
  { mk3(a)(b)(c) =>
      match c with { wrap(x) => match x with { mk(n) => n } }
  }

let main: int = get(build(mk(7)))
    |};

  (* Test 61: A match consumes its scrutinee *)
  run_test
    ~name: "Scrutinee used again in its branch"
    ~expected: 632
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let sum(xs: list(int)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => x + sum(rest)
  }

let len(xs: list(int)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => 1 + len(rest)
  }

let both(xs: list(int)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => (sum(xs) * 100) + (len(xs) * 10) + len(rest)
  }

let main: int = both(cons{int}(1)(cons{int}(2)(cons{int}(3)(nil{int}))))
    |};

  (* Test 62: Both arguments need their own name *)
  run_test
    ~name: "Constructor applied to the same variable twice"
    ~expected: 77
    {|
data box: type where
  { mk: int -> box
  }

data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let unbox(b: box): int = match b with { mk(n) => n }

let dup(b: box): pair(box)(box) = mk_pair{box}{box}(b)(b)

let main: int =
  match dup(mk(7)) with
  { mk_pair{_}{_}(x)(y) => unbox(x) + (unbox(y) * 10)
  }
    |};

  (* Test 63: The destination of the last field is not the root destination *)
  run_test
    ~name: "Unfold a three-field constructor"
    ~expected: 321
    {|
data box: type where
  { mk: int -> box
  }

data three: type where
  { mk3: box -> box -> box -> three
  }

let fill3(x: box)(d: dest(three)): unit =
  let (d1, d2, d3) = d @ mk3 in
  let _ = fill(d1)(mk(1)) in
  let _ = fill(d2)(mk(2)) in
  fill(d3)(x)

let run(n: int): int =
  let r = update alloc{three}() with { (d) => fill3(mk(n))(d) } in
  match finalize(r) with
  { mk3(a)(b)(c) =>
      match a with { mk(i) => match b with { mk(j) => match c with { mk(k) =>
        i + (j * 10) + (k * 100) } } }
  }

let main: int = run(3)
    |};

  (* Test 64: The same below the root *)
  run_test
    ~name: "Unfold a three-field constructor recursively"
    ~expected: 78
    {|
data tri: type where
  { tip: int -> tri
  ; fork: tri -> tri -> tri -> tri
  }

let build(n: int)(d: dest(tri)): unit =
  if(n == 0) then fill(d)(tip(1))
  else
    let (d1, d2, d3) = d @ fork in
    let _ = build(n - 1)(d1) in
    let _ = fill(d2)(tip(10)) in
    build(n - 1)(d3)

let sum(t: tri): int =
  match t with
  { tip(n) => n
  ; fork(a)(b)(c) => sum(a) + sum(b) + sum(c)
  }

let run(n: int): int =
  let r = update alloc{tri}() with { (d) => build(n)(d) } in
  sum(finalize(r))

let main: int = run(3)
    |};

  (* Test 65: A boxed last field is not a filled root destination *)
  run_test
    ~name: "Three-field constructor matched inside a definition"
    ~expected: 1322
    {|
data box: type where
  { mk: int -> box
  }

data w: type where
  { wrap: box -> w
  }

data three: type where
  { mk3: w -> w -> w -> three
  }

let unw(x: w): int = match x with { wrap(b) => match b with { mk(n) => n } }

let get(t: three)(z: int): int =
  let y = z + 1 in
  match t with
  { mk3(a)(b)(c) => y + unw(a) + (unw(b) * 10) + (unw(c) * 100)
  }

let main: int = get(mk3(wrap(mk(1)))(wrap(mk(2)))(wrap(mk(3))))(1000)
    |};

  (* Test 66: The block of a filled root destination can be shared *)
  run_test
    ~name: "Finalized value used three times"
    ~expected: 444
    {|
data box: type where
  { mk: int -> box
  }

let unbox(b: box): int = match b with { mk(n) => n }

let run(x: int): int =
  let r = update alloc{box}() with { (d) => fill(d)(mk(x)) } in
  let b = finalize(r) in
  unbox(b) + (unbox(b) * 10) + (unbox(b) * 100)

let main: int = run(4)
    |};

  (* Test 67: The type of the match is only known from its branches *)
  run_test
    ~name: "Match bound by a let"
    ~expected: 1
    {|
data box: type where
  { mk: int -> box
  }

data lin wrap: type where
  { w: dest(box) -> wrap
  }

let run(x: int): int =
  let r = update alloc{box}() with { (d) =>
      let p = w(d) in
      let _ = match p with { w(d1) => fill(d1)(mk(x)) } in
      ()
    } in
  match finalize(r) with
  { mk(n) => n
  }

let main: int = run(1)
    |};

  (* Test 68: Its branches have to agree on that type *)
  run_reject_test
    ~name: "Reject: match branches of different types"
    ~code: "E0308" ~line: 8
    ~shows: ["expected int, found unit";
             "note: all branches have the same type"]
    {|
data flag: type where
  { tt: flag
  ; ff: flag
  }

let f(b: flag): int =
  let x = match b with { tt => 1 ; ff => () } in
  0

let main: int = 0
    |};

  (* Test 69: The same function fills the hole of an int and int fields *)
  run_test
    ~name: "Alloc at int"
    ~expected: 765
    {|
data ints: type where
  { mk2: int -> int -> ints
  }

let put(d: dest(int))(n: int): unit = fill(d)(n)

let run(n: int): int =
  let r = update alloc{int}() with { (d) => put(d)(n) } in
  let s = update alloc{ints}() with { (d) =>
      let (a, b) = d @ mk2 in
      let _ = put(a)(n + 1) in
      put(b)(n + 2)
    } in
  match finalize(s) with
  { mk2(x)(y) => finalize(r) + (x * 10) + (y * 100)
  }

let main: int = run(5)
    |};

  (* Test 70: The type is int only after monomorphization *)
  run_test
    ~name: "Alloc at int through polymorphic functions"
    ~expected: 6
    {|
let mk{a}(u: unit): lack(a)(dest(a)) = alloc{a}()

let fin{a}(r: lack(a)(unit)): a = finalize(r)

let run(n: int): int =
  let r = update mk{int}(()) with { (d) => fill(d)(n) } in
  fin{int}(r) + 1

let main: int = run(5)
    |};

  (* Test 71: An int with a hole is held in data and passed through updates *)
  run_test
    ~name: "Alloc at int held in data"
    ~expected: 28
    {|
data lin held: type where
  { hold: lack(int)(dest(int)) -> int -> held
  }

let later(h: held): int =
  match h with
  { hold(l)(n) =>
      let l2 = update l with { (d) => fill(d)(n * 3) } in
      let l3 = update l2 with { (u) => u } in
      finalize(l3) + n
  }

let main: int = later(hold(alloc{int}())(7))
    |};

  (* Test 72: The hidden type of a package is only known inside the match;
     the match is compiled once per type that is packed *)
  run_test
    ~name: "Existential package"
    ~expected: 5
    {|
data enum: type where
  { A: enum
  ; B: enum
  }

data some: type where
  { pack: {a} a -> (a -> a) -> (a -> int) -> some
  }

let use(p: some): int =
  match p with
  { pack{a}(v)(step)(f) => f(step(v))
  }

let flip(e: enum): enum =
  match e with
  { A => B
  ; B => A
  }

let rank(e: enum): int =
  match e with
  { A => 0
  ; B => 1
  }

let main: int =
  use(pack{int}(2)(fun(z: int) => z + 1)(fun(z: int) => z + 1))
    + use(pack{enum}(A)(flip)(rank))
    |};

  (* Test 73: So it cannot be the type of the match *)
  run_reject_test
    ~name: "Reject: pattern type variable escapes"
    ~code: "E0340" ~line: 7
    ~shows: ["--> file 1:7:26, in leak"]
    {|
data some: type where
  { pack: {a} a -> (a -> int) -> some
  }

let leak(p: some): int =
  let x = match p with { pack{a}(v)(f) => v } in
  0

let main: int = 0
    |};

  (* Test 74: A type variable of a pattern is not any type one likes *)
  run_reject_test
    ~name: "Reject: pattern type variable used as a known type"
    ~code: "E0308" ~line: 15
    ~shows: ["expected vec(a)('nat.zero), found vec(a)(m)";
             "------------ the declared result type"]
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let bad{a}{n: nat}(v: vec(a)(n)): vec(a)(zero) =
  match v with
  { nil{_} => nil{a}
  ; cons{_}{m}(x)(xs) => xs
  }

let main: int = 0
    |};

  (* Test 75: What a pattern reveals about a type holds in its branch only *)
  run_reject_test
    ~name: "Reject: inferred type relies on a refinement"
    ~code: "E0342" ~line: 13
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let f{a}{n: nat}(v: vec(a)(n)): int =
  let w = match v with { nil{_} => v ; cons{_}{m}(x)(xs) => v } in
  0

let main: int = 0
    |};

  (* Test 76: Nothing says what the type of x is *)
  run_reject_test
    ~name: "Reject: type left unknown"
    ~code: "E0350" ~line: 2
    {|
let f(n: int): int =
  let id = fun x => x in
  n

let main: int = 0
    |};

  (* Test 77: An annotation has to be the type of a value *)
  run_reject_test
    ~name: "Reject: ill-kinded annotation"
    ~code: "E0360" ~line: 8
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let f(n: int): int =
  let g: list -> int = fun x => 0 in
  n

let main: int = 0
    |};

  (* Test 78: Reduce may not inline a binder that is also passed on *)
  run_test
    ~name: "Object and continuation invoked once and passed on"
    ~expected: 23
    {|
code cell: type where
  { get: cell -> int
  }

let read(c: cell): int = get(c)

let f(n: int): int = 1 + (if(n == 0) then 5 else f(n - 1))

let main: int =
  let c = new cell { get => 7 } in
  get(c) + read(c) + f(3)
    |};

  (* Test 79: ∀ types over a type parameter, in a field, never instantiated *)
  run_test
    ~name: "Higher-rank types of other shapes"
    ~expected: 42
    {|
data enum: type where
  { A: enum
  ; B: enum
  }

data box: type where
  { mk: ({c} c -> c) -> box
  }

let pick(e: enum)(x: int): int =
  match e with
  { A => 0
  ; B => x
  }

let konst_of{a}(x: a): {c} c -> a = fun{c}(z: c) => x

let get_int(o: {c} c -> int): int = o{enum}(A) + o{int}(5)

let get_enum(o: {c} c -> enum): enum = o{int}(1)

let unbox(b: box): int =
  match b with
  { mk(g) => g{int}(2)
  }

let ignore(g: {c} c -> unit)(x: int): int = x

let main: int =
  pick(get_enum(konst_of{enum}(B)))(get_int(konst_of{int}(20)))
    + unbox(mk(fun{c}(z: c) => z))
    + ignore(fun{c}(z: c) => ())(0)
    |};

  (* Test 80: A ∀ type instantiated at ever larger types *)
  run_reject_test
    ~name: "Reject: higher-rank instantiation that grows"
    ~code: "E0710" ~line: 7
    ~shows: ["--> file 1:7:5, in grow"; "∀[0] → d[0]"]
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let grow(g: {c} c -> int)(x: int): int =
  g{int}(x) + grow(fun{d}(w: d) => g{list(d)}(nil{d}))(x)

let main: int = grow(fun{c}(z: c) => 1)(0)
    |};

  (* Test 81: add is called in types; head needs add(1)(1) to be a successor *)
  run_test
    ~name:"Promoted function (append)"
    ~expected:42
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let add(m: nat)(n: nat): nat =
  match m with
  { zero => n
  ; succ(k) => succ(add(k)(n))
  }

let append{a}{m: nat}{n: nat}(xs: vec(a)(m))(ys: vec(a)(n)): vec(a)(add(m)(n)) =
  match xs with
  { nil{_} => ys
  ; cons{_}{k}(x)(rest) => cons{a}{add(k)(n)}(x)(append{a}{k}{n}(rest)(ys))
  }

let head{a}{n: nat}(v: vec(a)(succ(n))): a =
  match v with
  { cons{_}{_}(x)(rest) => x
  }

let main: int =
  let xs = cons{int}{zero}(42)(nil{int}) in
  let ys = cons{int}{zero}(7)(nil{int}) in
  head{int}{succ(zero)}(append{int}{succ(zero)}{succ(zero)}(xs)(ys))
    |};

  (* Test 82: add(m)(n) is a successor or not, depending on m *)
  run_reject_test
    ~name: "Reject: match on a value whose index is a stuck call"
    ~code: "E0331" ~line: 20
    ~shows: ["help: match on a value whose type is indexed by m first"]
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let add(m: nat)(n: nat): nat =
  match m with
  { zero => n
  ; succ(k) => succ(add(k)(n))
  }

let empty{a}{m: nat}{n: nat}(v: vec(a)(add(m)(n))): int =
  match v with
  { nil{_} => 1
  ; cons{_}{k}(x)(rest) => 0
  }

let main: int = 0
    |};

  (* Test 83: Matching could never tell if such a constructor applies *)
  run_reject_test
    ~name: "Reject: call in the result type of a constructor"
    ~code: "E0216" ~line: 9
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data rope: nat -> type where
  { leaf: rope(succ(zero))
  ; join: {m: nat}{n: nat} rope(m) -> rope(n) -> rope(add(m)(n))
  }

let add(m: nat)(n: nat): nat =
  match m with
  { zero => n
  ; succ(k) => succ(add(k)(n))
  }

let main: int = 0
    |};

  (* Test 84: One-shot functions hold a linear value: a lambda written with
     =o, and a definition applied to its linear argument only *)
  run_test
    ~name: "One-shot functions"
    ~expected: 42
    {|
data lin ticket: type where
  { issue: int -> ticket
  }

let redeem(t: ticket): int =
  match t with
  { issue(n) => n
  }

let spend(t: ticket)(n: int): int = redeem(t) + n

let keep(t: ticket): int -o int = fun n =o redeem(t) + n

let once(f: int -o int)(n: int): int = f(n)

let main: int =
  let f = spend(issue(30)) in
  once(keep(issue(9)))(1) + f(2)
    |};

  (* Test 85: Such a function is called exactly once *)
  run_reject_test
    ~name: "Reject: one-shot function called twice"
    ~code: "E0401" ~line: 14
    ~shows: ["--> file 1:14:7, in main"]
    {|
data lin ticket: type where
  { issue: int -> ticket
  }

let redeem(t: ticket): int =
  match t with
  { issue(n) => n
  }

let spend(t: ticket)(n: int): int = redeem(t) + n

let main: int =
  let f = spend(issue(40)) in
  f(1) + f(1)
    |};

  (* Test 86: There is no conversion from -o to -> *)
  run_reject_test
    ~name: "Reject: one-shot function where an unrestricted one is expected"
    ~code: "E0308" ~line: 15
    {|
data lin ticket: type where
  { issue: int -> ticket
  }

let redeem(t: ticket): int =
  match t with
  { issue(n) => n
  }

let spend(t: ticket)(n: int): int = redeem(t) + n

let twice(f: int -> int): int = f(1) + f(1)

let main: int = twice(spend(issue(40)))
    |};

  (* Test 87: The components of a structure are reached by path, also
     constructors in patterns; inside it they are in scope *)
  run_test
    ~name: "Nested structures"
    ~expected: 42
    {|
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

  module Conv = struct
    let to_int(n: nat): int =
      match n with
      { zero => 0
      ; succ(k) => 1 + to_int(k)
      }
  end
end

let two: Nat.nat = Nat.succ(Nat.succ(Nat.zero))

let is_zero(n: Nat.nat): int =
  match n with
  { Nat.zero => 1
  ; Nat.succ(k) => 0
  }

let main: int = Nat.Conv.to_int(Nat.add(two)(two)) + 38 + is_zero(two)
    |};

  (* Test 88: A definition of one structure is called in the types of another *)
  run_test
    ~name: "Promoted function of another structure"
    ~expected: 42
    {|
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
end

module Vec = struct
  data vec: type -> Nat.nat -> type where
    { nil: {a} vec(a)(Nat.zero)
    ; cons: {a}{n: Nat.nat} a -> vec(a)(n) -> vec(a)(Nat.succ(n))
    }

  let append{a}{m: Nat.nat}{n: Nat.nat}(xs: vec(a)(m))(ys: vec(a)(n)): vec(a)(Nat.add(m)(n)) =
    match xs with
    { nil{_} => ys
    ; cons{_}{k}(x)(rest) => cons{a}{Nat.add(k)(n)}(x)(append{a}{k}{n}(rest)(ys))
    }

  let head{a}{n: Nat.nat}(v: vec(a)(Nat.succ(n))): a =
    match v with
    { cons{_}{_}(x)(rest) => x
    }
end

let main: int =
  let xs = Vec.cons{int}{Nat.zero}(42)(Vec.nil{int}) in
  let ys = Vec.cons{int}{Nat.zero}(7)(Vec.nil{int}) in
  Vec.head{int}{Nat.succ(Nat.zero)}(Vec.append{int}{Nat.succ(Nat.zero)}{Nat.succ(Nat.zero)}(xs)(ys))
    |};

  (* Test 89: Two structures can use the same names *)
  run_test
    ~name: "Same names in two structures"
    ~expected: 42
    {|
module A = struct
  data t: type where { mk: int -> t }
  let f(x: t): int = match x with { mk(n) => n + 1 }
end

module B = struct
  data t: type where { mk: int -> t }
  let f(x: t): int = match x with { mk(n) => n * 2 }
end

let main: int = A.f(A.mk(20)) + B.f(B.mk(10)) + 1
    |};

  (* Test 90: A module is in scope only after its definition *)
  run_reject_test
    ~name: "Reject: reference to a later module"
    ~code: "E0205" ~line: 2
    {|
let main: int = M.f(41)

module M = struct
  let f(x: int): int = x + 1
end
    |};

  (* Test 91: Outside a sealed module, an abstract type is not what
    implements it *)
  run_reject_test
    ~name: "Reject: sealed type used as its implementation"
    ~code: "E0308" ~line: 16
    ~shows: ["expected int, found Counter.t"]
    {|
signature COUNTER = sig
  type t
  val zero: t
  val incr(c: t): t
  val read(c: t): int
end

module Counter: COUNTER = struct
  type t = int
  let zero: t = 0
  let incr(c: t): t = c + 1
  let read(c: t): int = c
end

let main: int = Counter.zero + 42
    |};

  (* Test 92: The usage that a signature gives an abstract type binds its
    clients, whatever implements it *)
  run_reject_test
    ~name: "Reject: linear abstract type used twice"
    ~code: "E0401" ~line: 12
    ~shows: ["--> file 1:12:14, in twice"]
    {|
module Ticket: sig
  type lin t
  val issue(n: int): t
  val redeem(x: t): int
end = struct
  type t = int
  let issue(n: int): t = n
  let redeem(x: t): int = x
end

let twice(x: Ticket.t): int = Ticket.redeem(x) + Ticket.redeem(x)

let main: int = twice(Ticket.issue(21))
    |};

  (* Test 93: Clients of an unrestricted abstract type may copy its values *)
  run_reject_test
    ~name: "Reject: unrestricted abstract type implemented by a linear one"
    ~code: "E0504" ~line: 7
    {|
module Ticket: sig
  type t
  val issue(n: int): t
  val redeem(x: t): int
end = struct
  data lin t: type where { mk: int -> t }
  let issue(n: int): t = mk(n)
  let redeem(x: t): int = match x with { mk(n) => n }
end

let twice(x: Ticket.t): int = Ticket.redeem(x) + Ticket.redeem(x)

let main: int = twice(Ticket.issue(21))
    |};

  (* Test 94: Whether intlit can build an expr(S.t) depends on what S.t is *)
  run_reject_test
    ~name: "Reject: match that needs to know an abstract type"
    ~code: "E0330" ~line: 16
    ~shows: ["16 |   match e with\n   |   ^^^^^^^^^^^^"]
    {|
module S: sig
  type t
  val x: t
end = struct
  type t = int
  let x: t = 1
end

data expr: type -> type where
  { intlit: int -> expr(int)
  ; other: {a} a -> expr(a)
  }

let f(e: expr(S.t)): int =
  match e with
  { other{_}(x) => 1
  }

let main: int = f(other{S.t}(S.x)) + 41
    |};

  (* Test 95: A functor of two parameters, applied to the same module twice *)
  run_test
    ~name: "Functor of two parameters"
    ~expected: 42
    {|
signature ORD = sig
  type t
  val less(x: t)(y: t): int
end

module IntOrd = struct
  type t = int
  let less(x: int)(y: int): int =
    if(y == 0) then 0 else if(x == 0) then 1 else less(x - 1)(y - 1)
end

module Pair = functor (A: ORD) => functor (B: ORD) => struct
  data t: type where { pair: A.t -> B.t -> t }
  let less(p: t)(q: t): int =
    match p with
    { pair(a1)(b1) =>
        match q with
        { pair(a2)(b2) =>
            if(A.less(a1)(a2) == 0) then
              (if(A.less(a2)(a1) == 0) then B.less(b1)(b2) else 0)
            else 1
        }
    }
end

module IntPair = Pair(IntOrd)(IntOrd)

let main: int =
  40 * IntPair.less(IntPair.pair(1)(2))(IntPair.pair(1)(3))
  + IntPair.less(IntPair.pair(0)(9))(IntPair.pair(1)(3))
  + IntPair.less(IntPair.pair(2)(1))(IntPair.pair(3)(0))
  + IntPair.less(IntPair.pair(1)(3))(IntPair.pair(1)(2))
    |};

  (* Test 96: Each application of a functor declares the types of its body
    anew *)
  run_reject_test
    ~name: "Reject: types of two applications of a functor mixed"
    ~code: "E0308" ~line: 12
    ~shows: ["expected A.t, found B.t"]
    {|
module Empty = struct end

module Token = functor (X: sig end) => struct
  data t: type where { mk: int -> t }
  let get(x: t): int = match x with { mk(n) => n }
end

module A = Token(Empty)
module B = Token(Empty)

let main: int = A.get(B.mk(42))
    |};

  (* Test 97: In the functor f(x) is one-shot, as X.t is linear. It stays
    so where X.t is int. *)
  run_test
    ~name: "One-shot function over a linear abstract type"
    ~expected: 42
    {|
signature TICKET = sig
  type lin t
  val issue(n: int): t
  val redeem(x: t): int
end

module Spend = functor (X: TICKET) => struct
  let f(x: X.t)(n: int): int = X.redeem(x) + n
  let once(g: int -o int): int = g(1)
  let run(n: int): int = once(f(X.issue(n)))
end

module IntTicket = struct
  type t = int
  let issue(n: int): t = n
  let redeem(x: t): int = x
end

module A = Spend(IntTicket)

let main: int = A.run(41)
    |};

  (* Test 98: The components of an opened module by their own names *)
  run_test
    ~name: "Open"
    ~expected: 42
    {|
module Lib = struct
  module Nat = struct
    data nat: type where
      { zero: nat
      ; succ: nat -> nat
      }
    type count = nat
    let to_int(n: nat): int =
      match n with
      { zero => 0
      ; succ(k) => 1 + to_int(k)
      }
  end
  let twice(n: int): int = n + n
end

open Lib
open Nat

let pred(n: count): nat =
  match n with
  { zero => zero
  ; succ(k) => k
  }

let main: int = twice(20) + to_int(pred(succ(succ(succ(zero)))))
    |};

  (* Test 99: What main does not reach is checked in Melcore, not compiled *)
  run_test
    ~name: "Unreachable definition that cannot be monomorphized"
    ~expected: 42
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let grow{a}(x: a)(n: int): int =
  if(n == 0) then 0 else grow{list(a)}(cons{a}(x)(nil{a}))(n - 1)

let dead(n: int): int = grow{int}(1)(n)

let main: int = 42
    |};

  (* Test 100: A program of two files *)
  run_test
    ~name: "Library file and program file"
    ~expected: 42
    ~before: [{|
module Lib = struct
  let twice(n: int): int = n + n
end
    |}]
    {|
open Lib

let main: int = twice(21)
    |};

  (* Test 101: A file sees the files before it only *)
  run_reject_test
    ~name: "Reject: reference to a later file"
    ~code: "E0201"
    ~shows: ["Unbound name: helper"; "--> file 1:2:17, in main"]
    ~lacks: ["did you mean"]
    ~before: [{|
let main: int = helper(41)
    |}]
    {|
let helper(n: int): int = n + 1
    |};

  (* Test 102: Order of negative numbers, and an equality that does not hold *)
  run_test
    ~name: "Comparisons"
    ~expected: 1010
    {|
let b2i(b: bool): int = if(b) then 1 else 0

let main: int =
  b2i(0 - 5 < 3) * 1000 + b2i(3 < 0 - 5) * 100 + b2i(0 - 5 < 0 - 3) * 10
  + b2i(7 == 8)
    |};

  (* Test 103: && binds tighter than || *)
  run_test
    ~name: "Boolean operators"
    ~expected: 1011
    {|
let b2i(b: bool): int = if(b) then 1 else 0

let main: int =
  b2i(true || false && false) * 1000 + b2i((true || false) && false) * 100
  + b2i(false && true || true) * 10 + b2i(not(true) || not(false))
    |};

  (* Test 104: Bools in a list, at a type parameter, from a closure, and an
    if whose type is inferred *)
  run_test
    ~name: "Bools as values"
    ~expected: 1011
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let all(xs: list(bool)): bool =
  match xs with
  { nil{_} => true
  ; cons{_}(x)(rest) => x && all(rest)
  }

let any(xs: list(bool)): bool =
  match xs with
  { nil{_} => false
  ; cons{_}(x)(rest) => x || any(rest)
  }

let id{a}(x: a): a = x

let main: int =
  let small = fun(x: int) => x < 10 in
  let xs = cons{bool}(small(3))(cons{bool}(id{bool}(small(30)))(nil{bool})) in
  let hundreds = if(all(xs)) then 100 else 0 in
  hundreds + (if(any(xs)) then 10 else 0)
  + (if(id{bool}(not(all(xs)))) then 1 else 0) + id{int}(1000)
    |};

  (* Test 105: A bool goes through a destination like an int *)
  run_test
    ~name: "Destination of a bool"
    ~expected: 5
    {|
let f(d: dest(bool))(n: int): unit = fill(d)(n < 3)

let main: int =
  let init = alloc{bool}() in
  let r = update init with { (d) => f(d)(2) } in
  if(finalize(r)) then 5 else 6
    |};

  (* Test 106: A condition is a bool *)
  run_reject_test
    ~name: "Reject: int as a condition"
    ~code: "E0308" ~line: 2
    ~shows: ["expected bool, found int";
             "note: this is the condition of an `if`"]
    {|
let main: int = if(1) then 2 else 3
    |};

  (* Test 107: A bool is not a number *)
  run_reject_test
    ~name: "Reject: bool as a number"
    ~code: "E0308" ~line: 2
    ~shows: ["error[E0308]: type mismatch: expected int, found bool";
             "--> file 1:2:21, in main";
             "2 | let main: int = 1 + true";
             "  |                     ^^^^";
             "= note: this is an operand of `+`"]
    {|
let main: int = 1 + true
    |};

  (* Test 108: The binders of a clause are in the order of its arguments *)
  run_test
    ~name: "New clause with arguments of different types"
    ~expected: 42
    {|
code k: type where { two: k -> int -> unit -> int }

let v: k = new k { two(n)(u) => n + 1 }

let main: int = two(v)(41)(())
    |};

  (* Test 109: Both boxes are dropped before the sum, and 7 stays where the
    sum reads it *)
  run_test
    ~name: "Every variable dropped at once"
    ~expected: 42
    {|
data box: type where
  { mk: int -> box
  }

let main: int = (let u = mk(1) in 7) + (let w = mk(2) in 35)
    |};

  (* Test 110: The function ignores its argument, which is still evaluated *)
  run_test
    ~name: "Ignored argument that fills a destination"
    ~expected: 4242
    {|
let h(d: dest(int)): unit = (fun(u: unit) => ())(fill(d)(4242))

let main: int =
  let init = alloc{int}() in
  let r = update init with { (d) => h(d) } in
  finalize(r)
    |};

  (* Test 111: No type argument is written on a constructor, a pattern or a
    call, also where a polymorphic definition is an argument *)
  run_test
    ~name: "Type arguments left out"
    ~expected: 42
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
  match xs with
  { nil => nil
  ; cons(x)(rest) => cons(f(x))(map(f)(rest))
  }

let sum(xs: list(int)): int =
  match xs with
  { nil => 0
  ; cons(x)(rest) => x + sum(rest)
  }

let id{a}(x: a): a = x

let main: int = sum(map(id)(map(fun x => x * 2)(cons(1)(cons(20)(nil)))))
    |};

  (* Test 112: The clauses of new bind no type variables, and the destructors
    are called without type arguments *)
  run_test
    ~name: "Type arguments left out: dictionary"
    ~expected: 42
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

code option_monad: type where
  { ret: {a} option_monad -> a -> option(a)
  ; bnd: {a}{b} option_monad -> option(a) -> (a -> option(b)) -> option(b)
  }

let option_m: option_monad =
  new option_monad
  { ret(x) => some(x)
  ; bnd(o)(f) => match o with { none => none; some(v) => f(v) }
  }

let main: int =
  match bnd(option_m)(some(41))(fun x => ret(option_m)(x + 1)) with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 113: The function comes before the list that tells what p is *)
  run_test
    ~name: "Type arguments left out: function argument first"
    ~expected: 42
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

let fold{a}{b}(f: b -> a -> b)(init: b)(xs: list(a)): b =
  match xs with
  { nil => init
  ; cons(x)(rest) => fold(f)(f(init)(x))(rest)
  }

let main: int =
  fold(fun acc p => match p with { mk_tuple(x)(y) => acc + x * y })(0)
    (cons(mk_tuple(6)(7))(nil))
    |};

  (* Test 114: unfold without type arguments, and f() for a unit argument *)
  run_test
    ~name: "Type arguments left out: unfold, and f()"
    ~expected: 42
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let offset(u: unit): int = 2

let both(d: dest(list(int))): unit =
  let (d1, d2) = d @ cons in
  let u = fill(d1)(40) in fill(d2)(nil)

let main: int =
  let init = alloc{list(int)}() in
  let r = update init with { (d) => both(d) } in
  match finalize(r) with
  { nil => 0
  ; cons(x)(rest) => x + offset()
  }
    |};

  (* Test 115: An inferred type argument has to fit the bound as a written one *)
  run_reject_test
    ~name: "Reject: inferred linear type argument"
    ~code: "E0411" ~line: 8
    {|
data pair: type -> type -> type where
  { mk: {a}{b} a -> b -> pair(a)(b)
  }

let dup{a}(x: a): pair(a)(a) = mk(x)(x)

let f(d: dest(int)): pair(dest(int))(dest(int)) = dup(d)

let main: int = 0
    |};

  (* Test 116: Nothing says what the type argument of none is *)
  run_reject_test
    ~name: "Reject: type argument left unknown"
    ~code: "E0350" ~line: 7
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

let main: int = let x = none in 3
    |};

  (* Test 117: let! is bind and return! is return of the module; return!
    takes all of x + y *)
  run_test
    ~name: "Do block: option"
    ~expected: 63
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

let half(n: int): option(int) = if(n % 2 == 0) then some(n / 2) else none

let main: int =
  let r = do Option {
    let! x = half(84) in
    let! y = half(x) in
    return! x + y
  } in
  match r with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 118: A block is an expression: if, match and let go between the
    let!, and a let! can say the type of its variable *)
  run_test
    ~name: "Do block: control flow and annotation"
    ~expected: 200
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

let half(n: int): option(int) = if(n % 2 == 0) then some(n / 2) else none

let run(n: int): option(int) =
  do Option {
    let! x: int = half(n) in
    let y = x + 1 in
    if(y < 10) then none else
    let! z = half(y + 1) in
    match half(z) with
    { none => return! 0 - z
    ; some(w) => let! v = half(w) in return! v * 100
    }
  }

let main: int =
  match run(28) with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 119: The monadic values are functions from a state *)
  run_test
    ~name: "Do block: state"
    ~expected: 1234
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

module State = struct
  type m(a: type) = int -> tuple(a)(int)

  let return{a}(x: a): int -> tuple(a)(int) = fun s => mk_tuple(x)(s)

  let bind{a}{b}(x: int -> tuple(a)(int))(f: a -> int -> tuple(b)(int))
      : int -> tuple(b)(int) =
    fun s => match x(s) with { mk_tuple(v)(s2) => f(v)(s2) }

  let tick: int -> tuple(int)(int) = fun s => mk_tuple(s)(s + 1)
end

let three: int -> tuple(int)(int) =
  do State {
    let! a = State.tick in
    let! b = State.tick in
    let! c = State.tick in
    return! a * 100 + b * 10 + c
  }

let main: int =
  match three(1) with
  { mk_tuple(v)(s) => v * 10 + s
  }
    |};

  (* Test 120: This bind takes a one-shot function, so the rest of the block
    is one and can fill the destination *)
  run_test
    ~name: "Do block: linear state"
    ~expected: 42
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data lin state: type -> type -> type where
  { st: {s}{a} (s -o tuple(a)(s)) -> state(s)(a)
  }

module LinState = struct
  let run{s}{a}(m: state(s)(a))(x: s): tuple(a)(s) =
    match m with
    { st(f) => f(x)
    }

  let return{s}{a}(x: a): state(s)(a) = st(fun z =o mk_tuple(x)(z))

  let bind{s}{a}{b}(m: state(s)(a))(f: a -o state(s)(b)): state(s)(b) =
    st(fun z =o
      match run(m)(z) with
      { mk_tuple(v)(z2) => run(f(v))(z2)
      })

  let tick(): state(int)(unit) = st(fun z =o mk_tuple(())(z + 1))

  let get(): state(int)(int) = st(fun z =o mk_tuple(z)(z))
end

let put_into(d: dest(int)): state(int)(unit) =
  do LinState {
    let! u = LinState.tick() in
    let! z = LinState.get() in
    return! fill(d)(z)
  }

let main: int =
  let init = alloc{int}() in
  let r = update init with
    { (d) =>
      match LinState.run(put_into(d))(41) with
      { mk_tuple(u)(z) => u
      }
    }
  in
  finalize(r)
    |};

  (* Test 121: The module of a block is the parameter of a functor *)
  run_test
    ~name: "Do block: functor over a monad"
    ~expected: 42
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

signature MONAD = sig
  type m: type -> type
  val return{a}(x: a): m(a)
  val bind{a}{b}(x: m(a))(f: a -> m(b)): m(b)
end

module OptionMonad = struct
  type m(a: type) = option(a)

  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

module Lift = functor (M: MONAD) => struct
  let map{a}{b}(f: a -> b)(x: M.m(a)): M.m(b) =
    do M { let! v = x in return! f(v) }

  let both{a}(x: M.m(a))(y: M.m(a)): M.m(a) =
    do M { let! _ = x in y }
end

module L = Lift(OptionMonad)

let main: int =
  match L.both(some(0))(L.map(fun x => x + 1)(some(41))) with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 122: let! and return! are those of the innermost block *)
  run_test
    ~name: "Do block: nested blocks"
    ~expected: 20
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

module List = struct
  let append{a}(xs: list(a))(ys: list(a)): list(a) =
    match xs with
    { nil => ys
    ; cons(x)(rest) => cons(x)(append(rest)(ys))
    }

  let return{a}(x: a): list(a) = cons(x)(nil)

  let bind{a}{b}(xs: list(a))(f: a -> list(b)): list(b) =
    match xs with
    { nil => nil
    ; cons(x)(rest) => append(f(x))(bind(rest)(f))
    }

  let sum(xs: list(int)): int =
    match xs with
    { nil => 0
    ; cons(x)(rest) => x + sum(rest)
    }
end

let half(n: int): option(int) = if(n % 2 == 0) then some(n / 2) else none

let main: int =
  List.sum(do List {
    let! x = cons(1)(cons(2)(nil)) in
    let! y = cons(10)(cons(4)(nil)) in
    let o = do Option { let! h = half(y) in return! h + x } in
    return! (match o with { none => 0; some(v) => v })
  })
    |};

  (* Test 123: Outside of a block no module says what bind is *)
  run_reject_test
    ~name: "Reject: let! outside of a do block"
    ~code: "E0608" ~line: 8
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

let main: int =
  match (let! x = some(1) in some(x)) with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 124: The module of a block has to define bind *)
  run_reject_test
    ~name: "Reject: do block of a module without bind"
    ~code: "E0609" ~line: 12
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

module Nothing = struct
  let one: int = 1
end

let main: int =
  match do Nothing { let! x = some(1) in some(x) } with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 125: Words of the runtime are 0 at first, written and read by
    address, and slot gives the address of a word after the first one *)
  run_test
    ~name: "Unsafe: words, poke, peek, slot and release"
    ~expected: 42
    {|
let main: int =
  let a = Unsafe.words(3) in
  let z = Unsafe.peek(a + 16) in
  let _ = Unsafe.poke(a)(2) in
  let _ = Unsafe.poke(Unsafe.slot(a)(1))(40) in
  let r = z + Unsafe.peek(a) + Unsafe.peek(a + 16) in
  let _ = Unsafe.release(a) in
  r
    |};

  (* Test 126: The abstract machine counts what the runtime hands out *)
  run_fail_test
    ~name: "Unsafe: words that are not released"
    ~expected: "1 allocations were not released"
    {|
let main: int =
  let a = Unsafe.words(3) in
  Unsafe.peek(a) + 5
    |};

  (* Test 127: Only what is allocated can be released *)
  run_fail_test
    ~name: "Unsafe: words that are released twice"
    ~expected: "release of an address that is not allocated"
    {|
let main: int =
  let a = Unsafe.words(3) in
  let _ = Unsafe.release(a) in
  let _ = Unsafe.release(a) in
  5
    |};

  (* Test 128: An if tests a comparison itself, with a literal as its second
    operand if there is one. The numbers come out of a recursion, so that
    no test is decided before the program runs, except in folded. *)
  run_test
    ~name: "If: the forms of its test"
    ~expected: 72
    {|
let later(n: int)(k: int): int = if(k == 0) then n else later(n)(k - 1)

let sign(n: int): int = if(n < 0) then 0 - 1 else if(n == 0) then 0 else 1

let big(n: int): int = if(n == 100000) then 1 else if(n < 5000) then 2 else 3

let left(n: int): int = if(0 < n) then 1 else 0

let both(a: int)(b: int): int =
  if(not(a < b)) then (if(not(a == b)) then 1 else 2) else 3

let folded(n: int): int = if(3 < 5) then (if(true) then n else 0) else 1000

let keep(a: int)(b: int): int =
  let c = a == b in
  if(c) then (if(c) then 10 else 20) else (if(c) then 30 else 40)

let main: int =
  let five = later(5)(1) in
  let seven = later(7)(2) in
  sign(0 - five) + sign(five - 5) + sign(seven)
  + big(later(100000)(1)) + big(seven) + big(seven + 5000)
  + left(seven) + left(0 - seven)
  + both(seven + 2)(seven) + both(seven)(seven) + both(five)(seven)
  + folded(seven + 2)
  + keep(seven)(seven) + keep(five)(seven)
    |};

  (* Test 129: An abort has the type that its place asks for, and nothing
    runs after it *)
  run_fail_test
    ~name: "Unsafe: abort at a data type"
    ~expected: "aborted with code 3"
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let tail(xs: list(int)): list(int) =
  match xs with
  { nil => Unsafe.abort(3)
  ; cons(x)(rest) => rest
  }

let sum(xs: list(int)): int =
  match xs with
  { nil => 0
  ; cons(x)(rest) => x + sum(rest)
  }

let main: int = sum(tail(cons(1)(cons(2)(nil)))) + sum(tail(nil))
    |};

  (* Test 130: The variable of a ∀ type is known only inside of it: the
    result of open_with cannot be a type that names b *)
  run_reject_test
    ~name: "Reject: a type variable of a function type in its result"
    ~code: "E0341" ~line: 9
    {|
data box: type -> type where
  { box: {a} a -> box(a)
  }

let open_with{r}(f: {b} box(b) -> r): r = f{int}(box{int}(1))

let main: int =
  match open_with(fun{b}(x: box(b)) => x) with
  { box{_}(n) => 1
  }
    |};

  (* Test 131: A function of C with three arguments, on bytes that the
    program wrote one by one *)
  run_test
    ~name: "extern: write, and bytes"
    ~expected: 108
    ~output: "Hi\n"
    {|
let extern write(fd: int)(p: int)(n: int): int = "write"

let main: int =
  let p = Unsafe.words(2) in
  let a = Unsafe.poke8(p)(72) in
  let b = Unsafe.poke8(p + 1)(105) in
  let c = Unsafe.poke8(p + 2)(10) in
  let n = write(1)(p)(3) in
  let x = Unsafe.peek8(p + 1) in
  let r = Unsafe.release(p) in
  n + x
    |};

  (* Test 132: A word is eight bytes, the lowest first. A byte is written
    without its neighbours, and only the low byte of the value is. *)
  run_test
    ~name: "Unsafe: bytes and words of the same memory"
    ~expected: 725204865
    {|
let main: int =
  let p = Unsafe.words(2) in
  let a = Unsafe.poke(p)(0 - 1) in
  let b = Unsafe.poke8(p + 3)(200) in
  let c = Unsafe.poke8(p + 8)(1) in
  let d = Unsafe.poke8(p + 9)(2) in
  let e = Unsafe.poke8(p + 10)(1000) in
  let x = Unsafe.peek8(p + 3) + Unsafe.peek8(p + 2) + Unsafe.peek8(p + 4) in
  let w = Unsafe.peek(p + 8) in
  let r = Unsafe.release(p) in
  x * 1000000 + w
    |};

  (* Test 133: A string literal is make and set of whatever module Str is
    in scope: here one that only adds up the length and the bytes *)
  run_test
    ~name: "String literal: make and set of the module Str"
    ~expected: 3294
    {|
module Str = struct
  let make(n: int)(v: int): int = n * 1000
  let set(s: int)(i: int)(v: int): int = s + v
end

let main: int = "abc"
    |};

  (* Test 134: A let takes a value apart: by its one constructor, or a
    pair by parentheses. An unfold begins like the latter. *)
  run_test
    ~name: "Let by constructor, let (x, y), and unfold next to them"
    ~expected: 15
    {|
data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

data lin ticket: type where
  { issue: int -> int -> ticket
  }

data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let sum(xs: list(int)): int =
  match xs with
  { nil => 0
  ; cons(x)(rest) => x + sum(rest)
  }

let both(n: int): tuple(int)(tuple(int)(int)) =
  make(n)(make(n + 1)(n + 2))

let main: int =
  let (a, rest) = both(1) in
  let (b, c) = rest in
  let issue(x)(y) = issue(a)(b + c) in
  let init = alloc{list(int)}() in
  let r =
    update init with
    { (ds) =>
        let (d, ds) = ds @ cons in
        let _ = fill(d)(x * 10 + y) in
        fill(ds)(nil)
    }
  in
  sum(finalize(r))
    |};

  (* Test 135: let x = f(&y) in u is let (x, y) = f(y) in u: with a type
    for x, and with &y as any of the arguments *)
  run_test
    ~name: "&: the call gives the variable back"
    ~expected: 2483
    {|
data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

let step(n: int): tuple(int)(int) = make(n * 2)(n + 1)

let scaled(k: int)(n: int)(d: int): tuple(int)(int) =
  make(k * n / d)(n + 10)

let main: int =
  let counter = 1 in
  let a = step(&counter) in
  let b: int = step(&counter) in
  let c = scaled(9)(&counter)(1) in
  a * 1000 + b * 100 + c * 3 + counter - 11
    |};

  (* Test 136: A call gives a pair back: its result and one variable *)
  run_reject_test
    ~name: "Reject: two arguments with &"
    ~code: "E0606" ~line: 11
    {|
data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

let both(m: int)(n: int): tuple(int)(int) = make(m)(n)

let main: int =
  let m = 1 in
  let n = 2 in
  let k = both(&m)(&n) in
  k
    |};

  (* Test 137: Only the call that is the right side of a let can have an
    argument with &: there the variable is bound again *)
  run_reject_test
    ~name: "Reject: & where no let takes the variable back"
    ~code: "E0607" ~line: 14
    {|
data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

let step(n: int): tuple(int)(int) = make(n * 2)(n + 1)

let first(p: tuple(int)(int)): int =
  let (a, b) = p in
  a

let main: int =
  let n = 1 in
  let k = first(step(&n)) in
  k
    |};

  (* Test 138: The operators on two floats, and a float as an int *)
  run_test
    ~name: "Floats: arithmetic and comparison"
    ~expected: 71
    {|
let half(x: float): float = x / 2.0

let main: int =
  let a = 1.5 + 2.25 in
  let b = half(a * 4.0) in
  let c = if(b < 8.0) then b - 0.5 else 0.0 in
  let n = Unsafe.to_int(c * 10.0) in
  if(c == 7.0) then n + 1 else 0
    |};

  (* Test 139: With a NaN, == and < are false, where an if decides on them
    and where they are values. The digits of special are 1 where the line
    holds: all but the first three and the last one. *)
  run_test
    ~name: "Floats: NaN, infinity, negative zero, conversions and bits"
    ~expected: 11111110130200
    {|
let neg(x: float): float = 0.0 - x

let flag(b: bool): int = if(b) then 1 else 0

let first(nan: float)(inf: float): int =
  flag(nan == nan) * 10000 + flag(nan < 1.0) * 1000 + flag(1.0 < nan) * 100
  + flag(1.0e300 < inf) * 10 + flag(neg(inf) < neg(1.0e300))

let second(u: unit): int =
  flag(Unsafe.to_int(neg(2.75)) == 0 - 2) * 100000
  + flag(Unsafe.bits_of_float(1.0) == 4607182418800017408) * 10000
  + flag(Unsafe.float_of_bits(4611686018427387904) == 2.0) * 1000
  + flag(Unsafe.to_float(0 - 3) == neg(3.0)) * 100
  + flag(0.0 * neg(1.0) == 0.0) * 10
  + flag(Unsafe.bits_of_float(0.0 * neg(1.0)) == 0)

let pick(x: float)(y: float): int =
  let less = x < y in
  let equal = x == y in
  (if(x < y) then 100000 else 0) + (if(x == y) then 0 else 10000)
  + (if(less || equal) then 100 else 0)

let main: int =
  let zero = 0.0 in
  let nan = zero / zero in
  let special = first(nan)(1.0 / zero) * 1000000 + second(()) in
  let picks = pick(nan)(1.0) + pick(1.0)(2.0) + pick(2.0)(2.0) + pick(1.0)(nan) in
  special * 1000000 + picks
    |};

  (* Test 140: Nothing turns an int into a float by itself *)
  run_reject_test
    ~name: "Reject: a float plus an int"
    ~code: "E0308" ~line: 2
    ~shows: ["expected float, found int"]
    {|
let main: int = Unsafe.to_int(1.5 + 1)
    |};

  (* Test 141: Not every operator on ints is one on floats *)
  run_reject_test
    ~name: "Reject: the remainder of floats"
    ~code: "E0308" ~line: 2
    ~shows: ["expected int, found float"]
    {|
let main: int = Unsafe.to_int(1.5 % 2.0)
    |};

  (* Test 142: A float through the steps of a loop: the sum of 1/i^2 up to
    1000, which is pi^2/6 less about 1/1000, and Newton's iteration for the
    square root of 2 *)
  run_test
    ~name: "Floats: loops"
    ~expected: 141585749
    {|
let basel(i: int)(n: int)(acc: float): float =
  if(n < i) then acc
  else
    let x = Unsafe.to_float(i) in
    basel(i + 1)(n)(acc + 1.0 / (x * x))

let abs(x: float): float = if(x < 0.0) then 0.0 - x else x

let newton(a: float)(x: float)(steps: int): float =
  let next = (x + a / x) / 2.0 in
  if(abs(next - x) < 1.0e-12) then next
  else if(steps == 0) then 0.0
  else newton(a)(next)(steps - 1)

let main: int =
  Unsafe.to_int(basel(1)(1000)(0.0) * 100000.0)
  + Unsafe.to_int(newton(2.0)(1.0)(50) * 100000000.0)
    |};

  (* Test 143: Floats as the fields of data, captured by a closure in more
    than one block, between ints as arguments, and at a type variable *)
  run_test
    ~name: "Floats: data, closures and arguments"
    ~expected: 109500
    {|
data shape: type where
  { circle: float -> shape
  ; rect: float -> float -> shape
  }

let area(s: shape): float =
  match s with
    { circle(r) => r * r * 3.0
    ; rect(w)(h) => w * h
    }

let mix(a: int)(x: float)(b: int)(y: float)(c: int): float =
  Unsafe.to_float(a) * x + Unsafe.to_float(b) * y + Unsafe.to_float(c)

let capture(a: float)(b: float)(c: float)(d: float)(e: float): float -> float =
  fun x => ((((a * x + b) * x + c) * x + d) * x + e)

let twice{a}(f: a -> a)(x: a): a = f(f(x))

let main: int =
  let m = mix(2)(1.5)(3)(0.5)(1) in
  let p = capture(1.0)(2.0)(3.0)(4.0)(5.0) in
  let partial = mix(1)(m * 2.0)(1) in
  let quarter = twice{float}(fun x => x / 2.0)(m * 2.0) in
  Unsafe.to_int((p(2.0) + m * 2.0 + quarter + area(circle(2.0))
    + area(rect(1.5)(4.0)) + partial(quarter)(7)) * 1000.0)
    |};

  (* Test 144: C functions that take and return floats. The floats in use
    stay what they are across the calls. *)
  run_test
    ~name: "Extern: floats"
    ~expected: 24157
    {|
let extern sqrt(x: float): float = "sqrt"
let extern pow(x: float)(y: float): float = "pow"
let extern exp(x: float): float = "exp"
let extern log(x: float): float = "log"
let extern sin(x: float): float = "sin"
let extern cos(x: float): float = "cos"

let main: int =
  let a = sqrt(2.0) in
  let b = pow(a)(4.0) in
  let c = log(exp(3.0)) in
  let s = sin(1.0) in
  let d = s * s + cos(1.0) * cos(1.0) in
  Unsafe.to_int((a + b + c + d) * 1000.0) + Unsafe.to_int(pow(a)(2.0) * 7000.0 + 0.5) + 743
    |};

  (* Test 145: A float as what an alloc is filled with, and at two
    addresses of the runtime: taken in the other order, after the float
    registers held something else *)
  run_test
    ~name: "Floats: alloc and fill, take and put"
    ~expected: 19550
    {|
let boxed(x: float): float =
  let init = alloc{float}() in
  let r = update init with { (d) => fill(d)(x * 2.0) } in
  finalize(r)

let cell(x: float)(y: float): float =
  let p = Unsafe.words(4) in
  let _ = Unsafe.put(p)(x * 2.0) in
  let _ = Unsafe.put(Unsafe.slot(p)(1))(y + 0.25) in
  let z = (x + 1.0) * (y + 2.0) in
  let b = Unsafe.take{float}(Unsafe.slot(p)(1)) in
  let a = Unsafe.take{float}(p) in
  let _ = Unsafe.release(p) in
  a - b + z

let main: int = Unsafe.to_int((boxed(12.0) + cell(24.25)(3.0)) * 100.0)
    |};

  (* Test 146: A cast looks through the seal of a module: a sealed int as
    an int and back, and a sealed type with a parameter *)
  run_test
    ~name: "Unsafe.cast: through the seals of modules"
    ~expected: 4207
    {|
module Counter: sig
  type lin t
  val make(n: int): t
  val stop(c: t): int
end = struct
  type t = int
  let make(n: int): t = n
  let stop(c: t): int = c
end

module Wrapped: sig
  type box: type -> type
  val wrap{a}(x: a): box(a)
end = struct
  type box(a: type) = a
  let wrap{a}(x: a): box(a) = x
end

let peek(c: Counter.t): int =
  let n = Unsafe.cast{int}(c) in
  let again: Counter.t = Unsafe.cast(n + 1) in
  Counter.stop(again) * 100

let main: int =
  let b = Wrapped.wrap{int}(7) in
  peek(Counter.make(41)) + Unsafe.cast{int}(b)
    |};

  (* Test 147: A cast does not turn a value into one of another type *)
  run_reject_test
    ~name: "Reject: a cast of a list to an int"
    ~code: "E0701" ~line: 7
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let main: int = Unsafe.cast{int}(cons{int}(1)(nil{int}))
    |};

  (* Test 148: Two type variables are two types, whatever they stand for
    where the function is used *)
  run_reject_test
    ~name: "Reject: a cast between two type variables"
    ~code: "E0701" ~line: 2
    ~shows: ["in coerce"]
    {|
let coerce{a}{b}(x: a): b = Unsafe.cast{b}(x)

let main: int = coerce{bool}{int}(true)
    |};

  (* Test 149: A linear value lives across a check that may abort. Where
    the program ends nothing is dropped: a linear value could not be *)
  run_test
    ~name: "Abort: a linear value across a check that passes"
    ~expected: 7
    {|
data lin box: type where { box: int -> box }

let grow(n: int): box =
  if(n == 0) then box(0)
  else
    let box(v) = grow(n - 1) in
    box(v + 1)

let later(n: int): int = if(n == 0) then 0 else later(n - 1) + 1

let main: int =
  let b = grow(5) in
  let i = later(2) in
  let c = if(i < 3) then i else Unsafe.abort(1) in
  let box(v) = b in
  c + v
    |};

  (* Test 150: and the check fails *)
  run_fail_test
    ~name: "Abort: a linear value across a check that fails"
    ~expected: "aborted with code 1"
    {|
data lin box: type where { box: int -> box }

let grow(n: int): box =
  if(n == 0) then box(0)
  else
    let box(v) = grow(n - 1) in
    box(v + 1)

let later(n: int): int = if(n == 0) then 0 else later(n - 1) + 1

let main: int =
  let b = grow(5) in
  let i = later(4) in
  let c = if(i < 3) then i else Unsafe.abort(1) in
  let box(v) = b in
  c + v
    |};

  (* Test 151: A loop in a monad of functions. count gives a function after
    a test only, so it takes the state itself: with a closure for each
    round the machine would run out of steps *)
  run_test
    ~name: "Arity: a loop in a state monad of functions"
    ~expected: 333000500500
    {|
data both: type where { both: int -> int -> both }

module State = struct
  let return(x: int): int -> both = fun(s: int) => both(x)(s)

  let bind(m: int -> both)(f: int -> int -> both): int -> both =
    fun(s: int) =>
      let both(x)(s) = m(s) in
      f(x)(s)

  --- Gives the state and adds n to it
  let tick(n: int): int -> both = fun(s: int) => both(s)(s + n)
end

let count(i: int)(acc: int): int -> both =
  if(i == 0) then State.return(acc)
  else
    do State {
      let! x = State.tick(i) in
      count(i - 1)(acc + x)
    }

let main: int =
  let both(x)(s) = count(1000)(0)(0) in
  x % 1000000 * 1000000 + s
    |};

  (* Test 152: A function after a match: kept, passed on, and called at
    once *)
  run_test
    ~name: "Arity: a function after a match"
    ~expected: 103
    {|
data shape: type where { square: shape; double: shape }

let op(s: shape): int -> int =
  match s with
  { square => fun(x: int) => if(x < 0) then op(s)(0) else x * x
  ; double => fun(x: int) => x + x
  }

let twice(f: int -> int)(x: int): int = f(f(x))

let later(n: int): int = if(n == 0) then 0 else later(n - 1) + 1

let main: int =
  let f = op(square) in
  twice(f)(later(3)) + twice(op(double))(later(5)) + op(double)(later(1))
    |};

  (* Test 153: A type variable of higher kind at arguments. The types it
    stands for are found from the arguments; either(bool) is one *)
  run_test
    ~name: "Higher kind: a dictionary over a type constructor"
    ~expected: 16
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data either: type -> type -> type where
  { left: {a}{b} a -> either(a)(b)
  ; right: {a}{b} b -> either(a)(b)
  }

data mapper: (type -> type) -> type where
  { mk_mapper: {f: type -> type} ({a}{b} (a -> b) -> f(a) -> f(b)) -> mapper(f)
  }

let map_list{a}{b}(g: a -> b)(xs: list(a)): list(b) =
  match xs with
  { nil{_} => nil{b}
  ; cons{_}(x)(rest) => cons{b}(g(x))(map_list{a}{b}(g)(rest))
  }

let map_option{a}{b}(g: a -> b)(x: option(a)): option(b) =
  match x with
  { none{_} => none{b}
  ; some{_}(y) => some{b}(g(y))
  }

let lists(u: unit): mapper(list) =
  mk_mapper{list}(fun{a}{b}(g: a -> b)(xs: list(a)) => map_list{a}{b}(g)(xs))

let options(u: unit): mapper(option) =
  mk_mapper(fun{a}{b}(g: a -> b)(x: option(a)) => map_option{a}{b}(g)(x))

let incr{f: type -> type}(d: mapper(f))(x: f(int)): f(int) =
  match d with
  { mk_mapper(fmap) => fmap(fun(n: int) => n + 1)(x)
  }

let twice{f: type -> type}(d: mapper(f))(x: f(int)): f(int) =
  let y = incr{f}(d)(x) in
  incr{f}(d)(y)

let same{g: type -> type}{a}(x: g(a)): g(a) = x

--- t at its first argument is a type of one argument
let pass{t: type -> type -> type}(x: t(bool)(int)): t(bool)(int) = same(x)

let sum(xs: list(int)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => x + sum(rest)
  }

let main: int =
  let e: either(bool)(int) = same(pass{either}(right{bool}{int}(0))) in
  sum(twice{list}(lists(()))(cons{int}(1)(cons{int}(2)(nil{int}))))
  + (match incr(options(()))(some{int}(8)) with { none{_} => 0; some{_}(n) => n })
  + (match e with { left{_}{_}(b) => 100; right{_}{_}(n) => n })
    |};

  (* Test 154: in a ∀ type, in a method, and for an indexed type *)
  run_test
    ~name: "Higher kind: ∀ types, methods and indexed types"
    ~expected: 21
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data vec: type -> nat -> type where
  { vnil: {a} vec(a)(zero)
  ; vcons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let same{f: type -> type}(x: f(int)): f(int) = x

let both(g: {f: type -> type} f(int) -> f(int))(xs: list(int))(o: option(int)): int =
  let ys = g{list}(xs) in
  let p = g{option}(o) in
  (match ys with { nil{_} => 0; cons{_}(x)(rest) => x })
  + (match p with { none{_} => 0; some{_}(n) => n })

code visitor: type where
  { visit: {f: type -> type} visitor -> f(int) -> (f(int) -> int) -> int
  }

let plain(u: unit): visitor = new { visit{f}(x)(k) => k(x) }

let first(xs: list(int)): int =
  match xs with { nil{_} => 0; cons{_}(x)(rest) => x }

let keep{v: nat -> type}{n: nat}(x: v(succ(n))): v(succ(n)) = x

let head{n: nat}(xs: vec(int)(succ(n))): int =
  match xs with { vcons{_}{_}(x)(rest) => x }

let main: int =
  both(fun{f: type -> type}(x: f(int)) => same{f}(x))
    (cons{int}(3)(nil{int}))(some{int}(11))
  + visit{list}(plain(()))(cons{int}(2)(nil{int}))(first)
  + head{zero}(keep{vec(int)}{zero}(vcons{int}{zero}(5)(vnil{int})))
    |};

  (* Test 155: What a constructor hides can be of higher kind. With lin,
    it stands for a type of any usage *)
  run_test
    ~name: "Higher kind: a hidden type constructor"
    ~expected: 12
    {|
data cell: type -> type where
  { c: {a} a -> cell(a)
  }

data lin box: type -> type where
  { b: {a} a -> box(a)
  }

data wrap: type where
  { pack: {t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> wrap
  }

data store: type where
  { keep: {lin t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> store
  }

let cells(u: unit): wrap =
  pack{cell}(fun{a}(x: a) => c{a}(x))
    (fun{a}(x: cell(a)) => match x with { c{_}(y) => y })

let boxes(u: unit): store =
  keep{box}(fun{a}(x: a) => b{a}(x))
    (fun{a}(x: box(a)) => match x with { b{_}(y) => y })

let through(w: wrap)(n: int): int =
  match w with
  { pack{t}(put)(get) =>
      let x = put{int}(n) in
      get{int}(x) + get{int}(x) - n
  }

let stored(s: store)(n: int): int =
  match s with
  { keep{t}(put)(get) => get{int}(put{int}(n))
  }

let main: int = through(cells(()))(5) + stored(boxes(()))(7)
    |};

  (* Test 156: The values of a hidden linear type constructor are linear *)
  run_reject_test
    ~name: "Reject: value of a hidden linear type constructor used twice"
    ~code: "E0401" ~line: 9
    {|
data store: type where
  { keep: {lin t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> store
  }

let stored(s: store)(n: int): int =
  match s with
  { keep{t}(put)(get) =>
      let x = put{int}(n) in
      get{int}(x) + get{int}(x)
  }

let main: int = 0
    |};

  (* Test 157: A variable at a linear argument may stand for data *)
  run_reject_test
    ~name: "Reject: type variable at a linear argument used twice"
    ~code: "E0401" ~line: 6
    {|
data lin cell: type where
  { c: int -> cell
  }

let twice{t: type -> type}(x: t(cell))(f: t(cell) -> int): int = f(x) + f(x)

let main: int = 0
    |};

  (* Test 158: The values of a variable at arguments are not wrapped, and
    those of a codata type are *)
  run_reject_test
    ~name: "Reject: codata type for a type variable of higher kind"
    ~code: "E0702" ~line: 12
    {|
code stream: type -> type where
  { read: {a} stream(a) -> a
  }

data wrap: type where
  { pack: {t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> wrap
  }

let always{a}(x: a): stream(a) = new { read{_} => x }

let streams(u: unit): wrap =
  pack{stream}(fun{a}(x: a) => always{a}(x))(fun{a}(s: stream(a)) => read{a}(s))

let main: int = 0
    |};

  run_reject_test
    ~name: "Reject: type variable at too many arguments"
    ~code: "E0360" ~line: 2
    {|
let keep{t: type -> type}(x: t(int)(int)): int = 1

let main: int = 0
    |};

  run_reject_test
    ~name: "Reject: type argument of another kind"
    ~code: "E0360" ~line: 9
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let keep{a}(x: int): int = x

let main: int = keep{list}(1)
    |};

  (* Test 161: A sealed type of higher kind is hidden by a constructor.
    Linking tells that it is a data type *)
  run_test
    ~name: "Higher kind: an abstract type as the hidden type"
    ~expected: 7
    {|
signature BOX = sig
  type lin t: type -> type
  val put{a}(x: a): t(a)
  val get{a}(x: t(a)): a
end

module Box: BOX = struct
  data lin t: type -> type where { b: {a} a -> t(a) }
  let put{a}(x: a): t(a) = b{a}(x)
  let get{a}(x: t(a)): a = match x with { b{_}(y) => y }
end

data store: type where
  { keep: {lin t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> store
  }

let boxes(u: unit): store =
  keep{Box.t}(fun{a}(x: a) =>
    Box.put{a}(x))(fun{a}(x: Box.t(a)) => Box.get{a}(x))

let stored(s: store)(n: int): int =
  match s with
  { keep{t}(put)(get) => get{int}(put{int}(n))
  }

let main: int = stored(boxes(()))(7)
    |};

  run_reject_test
    ~name: "Reject: abstract type that is a codata type as the hidden type"
    ~code: "E0702" ~line: 18
    ~shows: ["the codata type Box.t is used without all its arguments"]
    {|
signature BOX = sig
  type t: type -> type
  val put{a}(x: a): t(a)
  val get{a}(x: t(a)): a
end

module Box: BOX = struct
  code t: type -> type where { force: {a} t(a) -> a }
  let put{a}(x: a): t(a) = new { force{_} => x }
  let get{a}(x: t(a)): a = force{a}(x)
end

data wrap: type where
  { pack: {t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> wrap
  }

let boxes(u: unit): wrap =
  pack{Box.t}(fun{a}(x: a) =>
    Box.put{a}(x))(fun{a}(x: Box.t(a)) => Box.get{a}(x))

let main: int = 0
    |};

  (* Test 163: What a constructor hides with {lin t} can be a linear type.
    A constructor that only holds functions over it is not linear itself *)
  run_test
    ~name: "Usage bound of a hidden type"
    ~expected: 16
    {|
data lin cell: type where
  { c: int -> cell
  }

data lin pkg: type where
  { pack: {lin t} t -> (t -> int) -> pkg
  }

data counter: type where
  { count: {lin t} (int -> t) -> (t -> t) -> (t -> int) -> counter
  }

let make(n: int): cell = c(n)
let step(x: cell): cell = match x with { c(n) => c(n + 1) }
let read(x: cell): int = match x with { c(n) => n }
let same(n: int): int = n

let once(p: pkg): int =
  match p with
  { pack{t}(x)(f) => f(x) }

let run(p: counter)(n: int): int =
  match p with
  { count{t}(make)(step)(read) => read(step(make(n)))
  }

let main: int =
  let p = count{cell}(make)(step)(read) in
  once(pack{cell}(c(4))(read)) + once(pack(0)(same)) + run(p)(4) + run(p)(6)
    |};

  (* Test 164: Without lin, what a constructor hides is unrestricted, also
    if the type it constructs is linear *)
  run_reject_test
    ~name: "Reject: linear type hidden as an unrestricted one"
    ~code: "E0411" ~line: 12
    {|
data lin cell: type where
  { c: int -> cell
  }

data lin pkg: type where
  { pack: {t} t -> (t -> int) -> pkg
  }

let read(x: cell): int = match x with { c(n) => n }

let main: int =
  match pack(c(4))(read) with { pack{t}(x)(f) => f(x) }
    |};

  run_reject_test
    ~name: "Reject: value of a hidden linear type used twice"
    ~code: "E0401" ~line: 7
    {|
data lin pkg: type where
  { pack: {lin t} t -> (t -> int) -> pkg
  }

let twice(p: pkg): int =
  match p with { pack{t}(x)(f) => f(x) + f(x) }

let main: int = 0
    |};

  (* Test 166: A type argument that is found is checked where the hidden
    type is in scope *)
  run_reject_test
    ~name: "Reject: hidden linear type as an unrestricted type argument"
    ~code: "E0411" ~line: 12
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

data lin pkg: type where
  { pack: {lin t} t -> (t -> int) -> pkg
  }

let dup{a}(x: a): pair(a)(a) = mk_pair{a}{a}(x)(x)

let twice(p: pkg): int =
  match p with
  { pack{t}(x)(f) =>
      match dup(x) with { mk_pair{_}{_}(y)(z) => f(y) + f(z) }
  }

let main: int = 0
    |};

  run_reject_test
    ~name: "Reject: field of a hidden linear type in an unrestricted data type"
    ~code: "E0410" ~line: 2
    {|
data held: type where
  { hold: {lin t} t -> (t -> int) -> held
  }

let main: int = 0
    |};

  (* Test 168: A method with a linear type parameter *)
  run_test
    ~name: "Usage bound of a type parameter of a method"
    ~expected: 5
    {|
data lin cell: type where
  { c: int -> cell
  }

let read(x: cell): int = match x with { c(n) => n }
let same(n: int): int = n

code feeder: type where
  { feed: {lin a} feeder -> a -> (a -> int) -> int
  }

let plain(u: unit): feeder = new { feed{a}(x)(f) => f(x) }

let main: int =
  let k = plain(()) in
  feed{cell}(k)(c(2))(read) + feed{int}(k)(3)(same)
    |};

  run_reject_test
    ~name: "Reject: method uses a value of its linear type parameter twice"
    ~code: "E0401" ~line: 6
    {|
code feeder: type where
  { feed: {lin a} feeder -> a -> (a -> int) -> int
  }

let doubled(u: unit): feeder = new { feed{a}(x)(f) => f(x) + f(x) }

let main: int = 0
    |};

  (* Test 170: The bounds of the hidden types are part of a declaration *)
  run_test
    ~name: "Usage bound of a hidden type in a signature"
    ~expected: 9
    {|
signature PKG = sig
  data lin cell: type where { c: int -> cell }
  data lin pkg: type where { pack: {lin t} t -> (t -> int) -> pkg }
  val read(x: cell): int
end

module Impl: PKG = struct
  data lin cell: type where { c: int -> cell }
  data lin pkg: type where { pack: {lin t} t -> (t -> int) -> pkg }
  let read(x: cell): int = match x with { c(n) => n }
end

module Use = functor (P: PKG) => struct
  let open_it(p: P.pkg): int = match p with { P.pack{t}(x)(f) => f(x) }
  let run(n: int): int = open_it(P.pack{P.cell}(P.c(n))(P.read))
end

module U = Use(Impl)

let main: int = U.run(9)
    |};

  run_reject_test
    ~name: "Reject: declaration with another bound than its specification"
    ~code: "E0504" ~line: 7
    {|
signature PKG = sig
  data lin pkg: type where { pack: {lin t} t -> (t -> int) -> pkg }
end

module Impl: PKG = struct
  data lin pkg: type where { pack: {t} t -> (t -> int) -> pkg }
end

let main: int = 0
    |};

  (* Test 172: A ∀ type whose variable is bound by lin: its values can be
    used at types of any usage. A definition, a function and a function
    around a definition are such values *)
  run_test
    ~name: "∀ type with a linear variable"
    ~expected: 9
    {|
data lin cell: type where
  { c: int -> cell
  }

let read(x: cell): int = match x with { c(n) => n }

let id{lin a}(x: a): a = x

let both(f: {lin a} a -> a)(n: int): int =
  read(f{cell}(c(n))) + f{int}(n)

let main: int =
  both(id)(1)
  + both(fun{lin a}(x: a) => x)(2)
  + both(fun{lin a}(x: a) => id{a}(x))(1) + 1
    |};

  (* Test 173: The two kinds of ∀ type are different types *)
  run_reject_test
    ~name: "Reject: function for unrestricted types as one for all types"
    ~code: "E0308" ~line: 15
    ~shows: ["expected {lin a} a -> pair(a)(a), found {a} a -> pair(a)(a)"]
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

let dup{a}(x: a): pair(a)(a) = mk_pair{a}{a}(x)(x)

let at_cell(f: {lin a} a -> pair(a)(a)): pair(cell)(cell) = f{cell}(c(1))

let main: int =
  match at_cell(dup) with { mk_pair{_}{_}(x)(y) => 0 }
    |};

  run_reject_test
    ~name: "Reject: ∀ type with an unrestricted variable at a linear type"
    ~code: "E0411" ~line: 8
    {|
data lin cell: type where
  { c: int -> cell
  }

let read(x: cell): int = match x with { c(n) => n }

let at_cell(f: {a} a -> a): int = read(f{cell}(c(1)))

let main: int = at_cell(fun{a}(x: a) => x)
    |};

  run_reject_test
    ~name: "Reject: function uses a value of its linear type variable twice"
    ~code: "E0401" ~line: 9
    ~shows: ["--> file 1:9:26, in main"]
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let apply(f: {lin a} a -> pair(a)(a)): pair(int)(int) = f{int}(1)

let main: int =
  match apply(fun{lin a}(x: a) => mk_pair{a}{a}(x)(x)) with
  { mk_pair{_}{_}(x)(y) => x + y
  }
    |};

  run_reject_test
    ~name: "Reject: value specified with another bound than it has"
    ~code: "E0503" ~line: 7
    ~shows: ["the value keep does not match its specification"; "in keep"]
    {|
signature S = sig
  val keep{a}(x: a): a
end

module M: S = struct
  let keep{lin a}(x: a): a = x
end

let main: int = M.keep{int}(1)
    |};

  run_reject_test
    ~name: "Reject: usage bound for a variable that is not one for types"
    ~code: "E0214" ~line: 7
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

let keep{lin n: nat}(x: int): int = x

let main: int = 0
    |};

  (* Test 178: A definition at some of its arguments holds them. Whether
    one is linear is what the bounds of its own type parameters say *)
  run_reject_test
    ~name: "Reject: definition that holds a value of its linear type parameter called twice"
    ~code: "E0401" ~line: 11
    {|
data lin cell: type where
  { c: int -> cell
  }

let read(x: cell): int = match x with { c(n) => n }

let hold{lin a}(x: a)(f: a -> int)(n: int): int = f(x) + n

let main: int =
  let g = hold{cell}(c(1))(read) in
  g(1) + g(2)
    |};

  (* Test 179: A bound on a type parameter that the constructed type
    mentions. box(stream(a)) is not linear at a linear a *)
  run_reject_test
    ~name: "Reject: field of a linear type parameter in an unrestricted data type"
    ~code: "E0410" ~line: 6
    {|
code stream: type -> type where
  { read: {a} stream(a) -> a
  }

data box: type -> type where
  { mk: {lin a} a -> box(stream(a))
  }

let main: int = 0
    |};

  (* Test 180: The dictionary of a monad, and a definition for any monad *)
  run_test
    ~name: "Higher kind: a codata type of monads"
    ~expected: 67
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

code monad: (type -> type) -> type where
  { return: {m: type -> type}{a} monad(m) -> a -> m(a)
  ; bind: {m: type -> type}{a}{b} monad(m) -> m(a) -> (a -> m(b)) -> m(b)
  }

let option_monad(u: unit): monad(option) =
  new
  { return{m}{a}(x) => some{a}(x)
  ; bind{m}{a}{b}(x)(f) =>
      match x with
      { none{_} => none{b}
      ; some{_}(y) => f(y)
      }
  }

let append{a}(xs: list(a))(ys: list(a)): list(a) =
  match xs with
  { nil{_} => ys
  ; cons{_}(x)(rest) => cons{a}(x)(append{a}(rest)(ys))
  }

let concat_map{a}{b}(xs: list(a))(f: a -> list(b)): list(b) =
  match xs with
  { nil{_} => nil{b}
  ; cons{_}(x)(rest) => append{b}(f(x))(concat_map{a}{b}(rest)(f))
  }

let list_monad(u: unit): monad(list) =
  new
  { return{m}{a}(x) => cons{a}(x)(nil{a})
  ; bind{m}{a}{b}(xs)(f) => concat_map{a}{b}(xs)(f)
  }

let add{m: type -> type}(d: monad(m))(mx: m(int))(my: m(int)): m(int) =
  bind{m}{int}{int}(d)(mx)(fun(x: int) =>
    bind{m}{int}{int}(d)(my)(fun(y: int) =>
      return{m}{int}(d)(x + y)))

let half(n: int): option(int) =
  if(n % 2 == 0) then some{int}(n / 2) else none{int}

let get(x: option(int)): int =
  match x with { none{_} => 0; some{_}(n) => n }

let sum(xs: list(int)): int =
  match xs with { nil{_} => 0; cons{_}(x)(rest) => x + sum(rest) }

let main: int =
  let o = option_monad(()) in
  let l = list_monad(()) in
  get(add{option}(o)(half(84))(half(42)))
  + get(add{option}(o)(half(84))(half(21)))
  + sum(add{list}(l)(cons{int}(1)(nil{int}))(cons{int}(2)(cons{int}(0)(nil{int}))))
    |};

  (* Test 181: A hidden type constructor is known in its branch only *)
  run_reject_test
    ~name: "Reject: hidden type constructor leaves its branch"
    ~code: "E0340" ~line: 7
    ~shows: ["inferred type t(int) mentions type variable t";
             "help: add a type annotation"]
    {|
data wrap: type where
  { pack: {t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> wrap
  }

let leak(w: wrap)(n: int): int =
  let x = match w with { pack{t}(put)(get) => put{int}(n) } in
  0

let main: int = 0
    |};

  (* Test 182: A definition with type parameters is a value of ∀ type, also
    as the field of a constructor *)
  run_test
    ~name: "Definition with type parameters as a field"
    ~expected: 3
    {|
data box: type where
  { pack: ({a} a -> a) -> box
  }

let id{a}(x: a): a = x

let boxed(u: unit): box = pack(id)

let use(b: box)(n: int): int =
  match b with { pack(f) => f{int}(n) }

let main: int = use(boxed(()))(3)
    |};

  (* Test 183: and as an argument. wrapped is copied into main, with new
    type variables in the type of pick; use calls itself and is not copied *)
  run_test
    ~name: "Definition with type parameters as an argument in a copied definition"
    ~expected: 100
    {|
let pick{a}(b: int)(x: a)(y: a): a = if(b == 0) then x else y

let use(p: {a} int -> a -> a -> a)(n: int): int =
  if(n == 0) then p{int}(n)(100)(7) else use(p)(n - 1)

let wrapped(n: int): int = use(pick)(n)

let main: int = wrapped(3)
    |};

  (* Test 184: Each application of a functor has a copy of its body. chosen
    is too large to be copied into main *)
  run_test
    ~name: "Definition with type parameters as a value in a functor body"
    ~expected: 107
    {|
signature BASE = sig
  type t
  val zero(u: unit): t
  val value(x: t): int
end

data box: type where
  { pack: {t} t -> ({a} t -> a -> a -> a) -> box
  }

module Make = functor (B: BASE) => struct
  let pick{a}(b: B.t)(x: a)(y: a): a = if(B.value(b) == 0) then x else y
  let boxed(u: unit): box = pack{B.t}(B.zero(()))(pick)
  let chosen(n: int): int =
    let f: {a} B.t -> a -> a -> a = pick in
    let z = B.zero(()) in
    let a = f{int}(z)(n)(1) in
    let b = f{int}(z)(a)(2) in
    let c = f{int}(z)(b)(3) in
    let d = f{int}(z)(c)(4) in
    let e = f{int}(z)(d)(5) in
    let g = f{int}(z)(e)(6) in
    let h = f{int}(z)(g)(7) in
    f{int}(z)(h)(8)
end

module Zero: BASE = struct
  type t = int
  let zero(u: unit): int = 0
  let value(x: int): int = x
end

module One: BASE = struct
  type t = int
  let zero(u: unit): int = 1
  let value(x: int): int = x
end

module A = Make(Zero)
module B = Make(One)

let use(b: box): int =
  match b with { pack{t}(z)(pick) => pick{int}(z)(100)(7) }

let main: int = use(A.boxed(())) + use(B.boxed(())) + A.chosen(0 - 8) + B.chosen(0)
    |};

  (* Test 185: A manifest type with a parameter is, without its argument, a
    type of higher kind: here the hidden type of a package, next to a data
    type. The definitions over it are fields as they are *)
  run_test
    ~name: "Manifest type with a parameter as the hidden type of a package"
    ~expected: 22
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

signature STACK = sig
  type lin t: type -> type
  val empty{a}(u: unit): t(a)
  val push{a}(x: a)(s: t(a)): t(a)
  val size{a}(s: t(a)): int
end

module Counted: STACK = struct
  type t(a: type) = tuple(list(a))(int)
  let empty{a}(u: unit): t(a) = mk_tuple{list(a)}{int}(nil{a})(0)
  let push{a}(x: a)(s: t(a)): t(a) =
    match s with
    { mk_tuple{_}{_}(xs)(n) => mk_tuple{list(a)}{int}(cons{a}(x)(xs))(n + 1)
    }
  let size{a}(s: t(a)): int =
    match s with { mk_tuple{_}{_}(xs)(n) => n }
end

module Plain: STACK = struct
  data lin t: type -> type where { st: {a} list(a) -> t(a) }
  let empty{a}(u: unit): t(a) = st{a}(nil{a})
  let push{a}(x: a)(s: t(a)): t(a) =
    match s with { st{_}(xs) => st{a}(cons{a}(x)(xs)) }
  let count{a}(xs: list(a)): int =
    match xs with { nil{_} => 0; cons{_}(x)(rest) => 10 + count{a}(rest) }
  let size{a}(s: t(a)): int =
    match s with { st{_}(xs) => count{a}(xs) }
end

data stack: type where
  { pack: {lin t: type -> type}
      ({a} unit -> t(a)) -> ({a} a -> t(a) -> t(a)) -> ({a} t(a) -> int) -> stack
  }

let counted(u: unit): stack =
  pack{Counted.t}(Counted.empty)(Counted.push)(Counted.size)

let plain(u: unit): stack =
  pack{Plain.t}(Plain.empty)(Plain.push)(Plain.size)

let use(s: stack): int =
  match s with
  { pack{t}(empty)(push)(size) =>
      size{int}(push{int}(1)(push{int}(2)(empty{int}(()))))
  }

let main: int = use(counted(())) + use(plain(()))
    |};

  (* Test 186: and where it is not sealed: an instance for a type of
    functions, without a data type around them *)
  run_test
    ~name: "Manifest type with a parameter as an instance of higher kind"
    ~expected: 42
    {|
module R = struct
  type reader(a: type) = int -> a
end

code monad: (type -> type) -> type where
  { return: {m: type -> type}{a} monad(m) -> a -> m(a)
  ; bind: {m: type -> type}{a}{b} monad(m) -> m(a) -> (a -> m(b)) -> m(b)
  }

let reader_monad: monad(R.reader) =
  new
  { return{m}{a}(x) => fun(e: int) => x
  ; bind{m}{a}{b}(r)(f) => fun(e: int) => f(r(e))(e)
  }

let add{m: type -> type}(d: monad(m))(mx: m(int))(my: m(int)): m(int) =
  bind{m}{int}{int}(d)(mx)(fun(x: int) =>
    bind{m}{int}{int}(d)(my)(fun(y: int) =>
      return{m}{int}(d)(x + y)))

let ask(): R.reader(int) = fun(e: int) => e

let main: int = add{R.reader}(reader_monad)(ask())(ask())(21)
    |};

  (* Test 187: With some of its arguments it is a type of higher kind too.
    again calls itself, so it is specialized at each of the two *)
  run_test
    ~name: "Manifest type at its first argument"
    ~expected: 42
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

module K = struct
  type keyed(k: type)(a: type) = tuple(a)(k)
end

let again{g: type -> type}{a}(n: int)(x: g(a)): g(a) =
  if(n == 0) then x else again{g}{a}(n - 1)(x)

let main: int =
  let p = again{K.keyed(bool)}{int}(3)(mk_tuple{int}{bool}(5)(true)) in
  let q = again{K.keyed(int)}{int}(2)(mk_tuple{int}{int}(30)(7)) in
  (match p with { mk_tuple{_}{_}(n)(b) => n })
  + (match q with { mk_tuple{_}{_}(n)(m) => n + m })
    |};

  (* Test 188: Its body can bind a type variable, and its argument can be
    one that is bound where it is applied *)
  run_test
    ~name: "Manifest type that binds a type variable, at a bound variable"
    ~expected: 9
    {|
module P = struct
  type const(a: type) = {b} b -> a
end

data box: type where
  { pack: {t: type -> type} ({c} c -> t(c)) -> ({c} t(c) -> c) -> box
  }

let mk(): box =
  pack{P.const}
    (fun{c}(x: c) => fun{b}(y: b) => x)
    (fun{c}(f: P.const(c)) => f{unit}(()))

let use(b: box): int =
  match b with
  { pack{t}(put)(get) => get{int}(put{int}(9))
  }

let main: int = use(mk())
    |};

  (* Test 189: A parameter of higher kind takes a data type or a manifest
    type *)
  run_test
    ~name: "Manifest type with a parameter of higher kind"
    ~expected: 9
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

module K = struct
  type keyed(k: type)(a: type) = tuple(a)(k)
end

module H = struct
  type ap(f: type -> type)(a: type) = f(a)
end

let same{g: type -> type}{a}(x: g(a)): g(a) = x

let main: int =
  (match same{H.ap(K.keyed(bool))}{int}(mk_tuple{int}{bool}(5)(true)) with
   { mk_tuple{_}{_}(n)(b) => n })
  + (match same{H.ap(list)}{int}(cons{int}(4)(nil{int})) with
     { nil{_} => 0; cons{_}(x)(rest) => x })
    |};

  (* Test 190: As the argument of a data type, it is written where the
    value is built; a match has it from the type of the value *)
  run_test
    ~name: "Manifest type as the argument of a data type of higher kind"
    ~expected: 5
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

module K = struct
  type keyed(k: type)(a: type) = tuple(a)(k)
end

data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

let first(x: tagged(K.keyed(bool))): int =
  match x with
  { tag{g}(p) => match p with { mk_tuple{_}{_}(n)(b) => n }
  }

let main: int = first(tag{K.keyed(bool)}(mk_tuple{int}{bool}(5)(true)))
    |};

  (* Test 191: The type of a functor's argument is abstract in its body and
    a manifest type once the functor is applied *)
  run_test
    ~name: "Functor that packs a type of its argument, a manifest type"
    ~expected: 7
    {|
signature BOX = sig
  type t: type -> type
  val put{a}(x: a): t(a)
  val get{a}(x: t(a)): a
end

data store: type where
  { pack: {t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> store
  }

module Pack = functor (B: BOX) => struct
  let boxes(u: unit): store = pack{B.t}(B.put)(B.get)
end

module Id = struct
  type t(a: type) = a
  let put{a}(x: a): a = x
  let get{a}(x: a): a = x
end

module P = Pack(Id)

let use(s: store)(n: int): int =
  match s with { pack{t}(put)(get) => get{int}(put{int}(n)) }

let main: int = use(P.boxes(()))(7)
    |};

  (* Test 192: It is as linear as its body *)
  run_test
    ~name: "Linear manifest type as a hidden type bound with lin"
    ~expected: 3
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

module L = struct
  type held(a: type) = tuple(cell)(a)
end

data lin stock: type where
  { pack: {lin t: type -> type} t(int) -> (t(int) -> int) -> stock
  }

let close(h: L.held(int)): int =
  match h with
  { mk_tuple{_}{_}(x)(n) => match x with { c(k) => k + n }
  }

let main: int =
  match pack{L.held}(mk_tuple{cell}{int}(c(1))(2))(close) with
  { pack{t}(x)(f) => f(x)
  }
    |};

  run_reject_test
    ~name: "Reject: linear manifest type hidden as an unrestricted one"
    ~code: "E0411" ~line: 24
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

module L = struct
  type held(a: type) = tuple(cell)(a)
end

data lin stock: type where
  { pack: {t: type -> type} t(int) -> (t(int) -> int) -> stock
  }

let close(h: L.held(int)): int =
  match h with
  { mk_tuple{_}{_}(x)(n) => match x with { c(k) => k + n }
  }

let main: int =
  match pack{L.held}(mk_tuple{cell}{int}(c(1))(2))(close) with
  { pack{t}(x)(f) => f(x)
  }
    |};

  (* Test 194: and data at it is linear where its usage is compared with a
    signature *)
  run_reject_test
    ~name: "Reject: data at a linear manifest type sealed as unrestricted"
    ~code: "E0504" ~line: 22
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

module L = struct
  type held(a: type) = tuple(cell)(a)
end

data tagged: (type -> type) -> type where
  { tag: {lin g: type -> type} int -> tagged(g)
  }

module M: sig
  type t
  val make(): t
end = struct
  type t = tagged(L.held)
  let make(): t = tag{L.held}(5)
end

let main: int =
  let x = M.make() in
  0
    |};

  (* Test 195: Such a type is written, not found: g(int) = tuple(int)(bool)
    has no solution that unification looks for *)
  run_reject_test
    ~name: "Reject: manifest type of higher kind that is not written"
    ~code: "E0308" ~line: 15
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

module K = struct
  type keyed(k: type)(a: type) = tuple(a)(k)
end

data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

let main: int =
  let x: tagged(K.keyed(bool)) = tag(mk_tuple{int}{bool}(5)(true)) in
  0
    |};

  (* Test 196: Two of them are two types, whatever their bodies *)
  run_reject_test
    ~name: "Reject: two manifest types of higher kind with one body"
    ~code: "E0308" ~line: 14
    ~shows: ["expected tagged(B.t), found tagged(A.t)";
             "   | " ^ String.make 42 ' ' ^ "^\n   | " ^ String.make 28 ' '
             ^ "----------- the declared result type"]
    {|
module A = struct
  type t(a: type) = int
end

module B = struct
  type t(a: type) = int
end

data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

let change(x: tagged(A.t)): tagged(B.t) = x

let main: int =
  match change(tag{A.t}(3)) with { tag{g}(n) => 0 }
    |};

  (* Test 197: Among the definitions of its own group an alias with all its
    arguments is replaced as it is written; without them it is the manifest
    type that it is after the group *)
  run_test
    ~name: "Alias without its argument next to its definition"
    ~expected: 7
    {|
type id(a: type) = a

data store: type where
  { pack: {t: type -> type} ({a} a -> t(a)) -> ({a} t(a) -> a) -> store
  }

let boxes(): store =
  pack{id}(fun{a}(x: a) => x)(fun{a}(x: a) => x)

let main: int =
  match boxes() with
  { pack{t}(put)(get) => get{int}(put{int}(7))
  }
    |};

  (* Test 198: A definition that is specialized applies its type parameter
    under a bound variable; the manifest type binds one itself *)
  run_test
    ~name: "Manifest type that binds a variable in a specialized definition"
    ~expected: 9
    {|
module P = struct
  type const(a: type) = {b} b -> a
end

let lift{g: type -> type}(k: int)(mk: {c} c -> g(c))(n: int): g(int) =
  if(k == 0) then mk{int}(n) else lift{g}(k - 1)(mk)(n)

let konst{c}(x: c): P.const(c) = fun{b}(y: b) => x

let main: int =
  let f: P.const(int) = lift{P.const}(3)(konst)(9) in
  f{unit}()
    |};

  (* Test 199: and so does its argument. The type at it is a type argument
    of same, which is specialized at it *)
  run_test
    ~name: "Manifest type that binds a variable at a type that binds one"
    ~expected: 9
    {|
module P = struct
  type const(a: type) = {b} b -> a
end

let same{a}(n: int)(x: a): a = if(n == 0) then x else same{a}(n - 1)(x)

let keep{g: type -> type}(n: int)(x: g({d} d -> d)): g({d} d -> d) =
  if(n == 0) then same{g({d} d -> d)}(1)(x) else keep{g}(n - 1)(x)

let main: int =
  let f: P.const({d} d -> d) =
    keep{P.const}(2)(fun{b}(y: b) => fun{d}(x: d) => x) in
  let h: {d} d -> d = f{unit}(()) in
  h{int}(9)
    |};

  (* Test 200: A manifest type that only names another type is that type,
    with or without its argument *)
  run_test
    ~name: "Manifest type that names a data type, without its argument"
    ~expected: 4
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

module M = struct
  type seq(a: type) = list(a)
end

data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

let as_list(x: tagged(M.seq)): tagged(list) = x

let main: int =
  match as_list(tag{M.seq}(cons{int}(4)(nil{int}))) with
  { tag{g}(xs) =>
      match xs with { nil{_} => 0; cons{_}(x)(rest) => x }
  }
    |};

  (* Test 201: An instance for a type of functions, with no module around
    the alias *)
  run_test
    ~name: "Alias of its group as an instance of higher kind"
    ~expected: 42
    {|
type reader(a: type) = int -> a

code monad: (type -> type) -> type where
  { return: {m: type -> type}{a} monad(m) -> a -> m(a)
  ; bind: {m: type -> type}{a}{b} monad(m) -> m(a) -> (a -> m(b)) -> m(b)
  }

let reader_monad(u: unit): monad(reader) =
  new
  { return{m}{a}(x) => fun(e: int) => x
  ; bind{m}{a}{b}(r)(f) => fun(e: int) => f(r(e))(e)
  }

let add{m: type -> type}(d: monad(m))(mx: m(int))(my: m(int)): m(int) =
  bind{m}{int}{int}(d)(mx)(fun(x: int) =>
    bind{m}{int}{int}(d)(my)(fun(y: int) =>
      return{m}{int}(d)(x + y)))

let ask(): reader(int) = fun(e: int) => e

let main: int = add{reader}(reader_monad(()))(ask())(ask())(21)
    |};

  (* Test 202: The aliases of a group at some of their arguments, at each
    other, under a name without parameters, and before their definition *)
  run_test
    ~name: "Aliases of one group without all their arguments"
    ~expected: 18
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

let same{g: type -> type}{a}(x: g(a)): g(a) = x

let early(x: tagged(late)): int =
  match x with { tag{g}(n) => n }

type keyed(k: type)(a: type) = tuple(a)(k)
type ap(f: type -> type)(a: type) = f(a)
type with_bool = keyed(bool)
type late(a: type) = int

let third(x: tagged(with_bool)): tagged(keyed(bool)) = x

let main: int =
  (match same{ap(keyed(bool))}{int}(mk_tuple{int}{bool}(5)(true)) with
   { mk_tuple{_}{_}(n)(b) => n })
  + (match same{ap(list)}{int}(cons{int}(4)(nil{int})) with
     { nil{_} => 0; cons{_}(x)(rest) => x })
  + (match third(tag{with_bool}(mk_tuple{int}{bool}(3)(true))) with
     { tag{g}(p) => match p with { mk_tuple{_}{_}(n)(b) => n } })
  + early(tag{late}(6))
    |};

  (* Test 203: An alias that only names another type is that type there
    too *)
  run_test
    ~name: "Alias of its group that names a data type, without its argument"
    ~expected: 4
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

type seq(a: type) = list(a)

data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

let as_list(x: tagged(seq)): tagged(list) = x

let main: int =
  match as_list(tag{seq}(cons{int}(4)(nil{int}))) with
  { tag{g}(xs) =>
      match xs with { nil{_} => 0; cons{_}(x)(rest) => x }
  }
    |};

  (* Test 204: A structure packs its own alias, which its signature does
    not mention *)
  run_test
    ~name: "Sealed structure that packs an alias of its own"
    ~expected: 2
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data stack: type where
  { pack: {t: type -> type}
      ({a} unit -> t(a)) -> ({a} a -> t(a) -> t(a)) -> ({a} t(a) -> int) -> stack
  }

module Counted: sig
  val stack(): stack
end = struct
  type t(a: type) = tuple(list(a))(int)
  let empty{a}(u: unit): t(a) = mk_tuple{list(a)}{int}(nil{a})(0)
  let push{a}(x: a)(s: t(a)): t(a) =
    match s with
    { mk_tuple{_}{_}(xs)(n) => mk_tuple{list(a)}{int}(cons{a}(x)(xs))(n + 1)
    }
  let size{a}(s: t(a)): int =
    match s with { mk_tuple{_}{_}(xs)(n) => n }
  let stack(): stack = pack{t}(empty)(push)(size)
end

let use(s: stack): int =
  match s with
  { pack{t}(empty)(push)(size) =>
      size{int}(push{int}(1)(push{int}(2)(empty{int}(()))))
  }

let main: int = use(Counted.stack(()))
    |};

  (* Test 205: A signature names its own alias without its argument, and
    the structure that it seals names its own *)
  run_test
    ~name: "Alias without its argument in a signature"
    ~expected: 5
    {|
data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

signature S = sig
  type t(a: type) = int
  val get(): tagged(t)
end

module M: S = struct
  type t(a: type) = int
  let get(): tagged(t) = tag{t}(5)
end

let main: int =
  match M.get() with { tag{g}(n) => n }
    |};

  (* Test 206: The usage of an alias follows from the aliases of the group
    that its body names, here one that is defined after it. Sealed as
    linear, the type is accepted *)
  run_test
    ~name: "Data at a linear alias of the group, sealed as linear"
    ~expected: 5
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

data tagged: (type -> type) -> type where
  { tag: {lin g: type -> type} int -> tagged(g)
  }

module M: sig
  type lin t
  val make(): t
  val close(x: t): int
end = struct
  type t = tagged(held)
  type held(a: type) = tuple(cell)(a)
  let make(): t = tag{held}(5)
  let close(x: t): int = match x with { tag{g}(n) => n }
end

let main: int = M.close(M.make())
    |};

  run_reject_test
    ~name: "Reject: data at a later linear alias sealed as unrestricted"
    ~code: "E0504" ~line: 18
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

data tagged: (type -> type) -> type where
  { tag: {lin g: type -> type} int -> tagged(g)
  }

module M: sig
  type t
  val make(): t
end = struct
  type t = tagged(held)
  type held(a: type) = tuple(cell)(a)
  let make(): t = tag{held}(5)
end

let main: int =
  let x = M.make() in
  0
    |};

  run_reject_test
    ~name: "Reject: data at an earlier linear alias sealed as unrestricted"
    ~code: "E0504" ~line: 19
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

data tagged: (type -> type) -> type where
  { tag: {lin g: type -> type} int -> tagged(g)
  }

module M: sig
  type t
  val make(): t
end = struct
  type held(a: type) = tuple(cell)(a)
  type t = tagged(held)
  let make(): t = tag{held}(5)
end

let main: int =
  let x = M.make() in
  0
    |};

  (* Test 209: An alias that names itself is rejected also where the name
    would not be replaced *)
  run_reject_test
    ~name: "Reject: alias that names itself without its argument"
    ~code: "E0212" ~line: 6
    {|
data tagged: (type -> type) -> type where
  { tag: {g: type -> type} int -> tagged(g)
  }

type t(a: type) = tagged(t)

let main: int = 0
    |};

  (* ===== Modules as values ===== *)

  (* Test 210: (module M: S) is a value of the type (module S), and
    let module X = (val t: S) in u opens such a value. Two sealed modules,
    one chosen when the program runs *)
  run_test
    ~name: "Module as a value: chosen at run time, opened and used"
    ~expected: 23
    {|
signature COUNTER = sig
  type t
  val init(): t
  val step(c: t): t
  val read(c: t): int
end

module Ones: COUNTER = struct
  type t = int
  let init(): int = 0
  let step(c: int): int = c + 1
  let read(c: int): int = c
end

data pair: type where
  { mk: int -> int -> pair
  }

module Tens: COUNTER = struct
  type t = pair
  let init(): pair = mk(0)(0)
  let step(c: pair): pair = match c with { mk(a)(b) => mk(a + 10)(b + 1) }
  let read(c: pair): int = match c with { mk(a)(b) => a }
end

let choose(n: int): (module COUNTER) =
  if(n == 0) then (module Ones: COUNTER) else (module Tens: COUNTER)

let run(c: (module COUNTER))(n: int): int =
  let module C = (val c: COUNTER) in
  let go: C.t = C.step(C.step(C.init())) in
  if(n == 0) then C.read(C.step(go)) else C.read(go)

let main: int = run(choose(0))(0) + run(choose(1))(1)
    |};

  (* Test 211: A functor packs a module of its body, whose type is that of
    the parameter. One value has a type parameter. The modules of two
    applications are in one list *)
  run_test
    ~name: "Module as a value: packed in a functor body"
    ~expected: 34
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

signature BASE = sig
  type t
  val zero(): t
  val next(x: t): t
  val value(x: t): int
end

signature STEPPER = sig
  type t
  val start(): t
  val twice(x: t): t
  val pick{a}(x: t)(y: a)(z: a): a
  val value(x: t): int
end

module Make = functor (B: BASE) => struct
  module Body = struct
    type t = B.t
    let start(): B.t = B.zero()
    let twice(x: B.t): B.t = B.next(B.next(x))
    let pick{a}(x: B.t)(y: a)(z: a): a = if(B.value(x) == 0) then y else z
    let value(x: B.t): int = B.value(x)
  end
  let stepper(): (module STEPPER) = (module Body: STEPPER)
end

module Ones: BASE = struct
  type t = int
  let zero(): int = 0
  let next(x: int): int = x + 1
  let value(x: int): int = x
end

module Fives: BASE = struct
  type t = int
  let zero(): int = 1
  let next(x: int): int = x + 5
  let value(x: int): int = x
end

module A = Make(Ones)
module B = Make(Fives)

let use(s: (module STEPPER)): int =
  let module S = (val s: STEPPER) in
  let x = S.start() in
  S.pick{int}(x)(1)(5) + S.value(S.twice(x)) * (S.pick{int}(x)(0)(1) * 4 + 1) / 2

let sum(xs: list((module STEPPER))): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(s)(rest) => use(s) + sum(rest)
  }

let main: int =
  sum(cons{(module STEPPER)}(A.stepper())
    (cons{(module STEPPER)}(B.stepper())(nil{(module STEPPER)})))
    |};

  (* Test 212: A value with parameters is passed as a function that calls
    it, so -> and -o are those of the signature: add of Plain is int -> int
    -> int, add of the signature t -> int -o t, since t is linear *)
  run_test
    ~name: "Module as a value: not sealed, at a signature with a linear type"
    ~expected: 25
    {|
signature CELL = sig
  type lin t
  val make(n: int): t
  val add(x: t)(n: int): t
  val close(x: t)(n: int): int
end

module Plain = struct
  type t = int
  let make(n: int): int = n
  let add(x: int)(n: int): int = x + n
  let close(x: int)(n: int): int = x * n
end

data lin cell: type where
  { c: int -> cell
  }

module Boxed = struct
  type t = cell
  let make(n: int): cell = c(n)
  let add(x: cell)(n: int): cell = match x with { c(k) => c(k + n) }
  let close(x: cell)(n: int): int = match x with { c(k) => k * n + 1 }
end

let run(p: (module CELL)): int =
  let module C = (val p: CELL) in
  let later = C.add(C.make(1)) in
  C.close(later(5))(2)

let main: int = run((module Plain: CELL)) + run((module Boxed: CELL))
    |};

  (* Test 213: S with type t = a is the signature at a type: the module is
    a dictionary for that type. O.t is then that type, also outside the
    term that opens O *)
  run_test
    ~name: "Module as a value: a signature at a type, as a dictionary"
    ~expected: 12
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

signature ORDERED = sig
  type t
  val less(x: t)(y: t): bool
end

module IntOrder = struct
  type t = int
  let less(x: int)(y: int): bool = x < y
end

module Backwards = struct
  type t = int
  let less(x: int)(y: int): bool = y < x
end

data flag: type where
  { off: flag
  ; on: flag
  }

module FlagOrder = struct
  type t = flag
  let less(x: flag)(y: flag): bool =
    match x with
    { off => match y with { off => false; on => true }
    ; on => false
    }
end

let largest{a}(ord: (module ORDERED with type t = a))(x: a)(xs: list(a)): a =
  let module O = (val ord: ORDERED with type t = a) in
  match xs with
  { nil{_} => x
  ; cons{_}(y)(rest) =>
      if(O.less(x)(y)) then largest{a}(ord)(y)(rest)
      else largest{a}(ord)(x)(rest)
  }

let numbers(): list(int) = cons{int}(7)(cons{int}(1)(cons{int}(4)(nil{int})))

let smaller{a}(ord: (module ORDERED with type t = a))(x: a)(y: a): a =
  let z =
    let module O = (val ord: ORDERED with type t = a) in
    let least: O.t = if(O.less(x)(y)) then x else y in
    least in
  z

let main: int =
  largest{int}((module IntOrder: ORDERED with type t = int))(3)(numbers())
  + largest{int}((module Backwards: ORDERED with type t = int))(3)(numbers())
  + smaller{int}((module IntOrder: ORDERED with type t = int))(1)(2)
  + (match largest{flag}((module FlagOrder: ORDERED with type t = flag))(off)
       (cons{flag}(on)(nil{flag})) with
     { off => 0; on => 3 })
    |};

  (* Test 214: A manifest type of the signature is what it stands for, in
    the values and where the module is opened *)
  run_test
    ~name: "Module as a value: signature with manifest types"
    ~expected: 7
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

signature BAG = sig
  type t
  type many = list(t)
  type tagged(a: type) = tuple(t)(a)
  val one(n: int): t
  val all(n: int): many
  val tag(x: t)(n: int): tagged(int)
  val weigh(x: t): int
end

module Ints: BAG = struct
  type t = int
  type many = list(int)
  type tagged(a: type) = tuple(int)(a)
  let one(n: int): int = n
  let all(n: int): list(int) = cons{int}(n)(cons{int}(n)(nil{int}))
  let tag(x: int)(n: int): tuple(int)(int) = mk_tuple{int}{int}(x)(n)
  let weigh(x: int): int = x
end

let count{a}(xs: list(a)): int =
  match xs with { nil{_} => 0; cons{_}(x)(rest) => 1 + count{a}(rest) }

let run(b: (module BAG)): int =
  let module B = (val b: BAG) in
  let xs: B.many = B.all(5) in
  let p: B.tagged(int) = B.tag(B.one(1))(4) in
  let ys: list(B.t) = cons{B.t}(B.one(0))(xs) in
  count{B.t}(ys) + (match p with { mk_tuple{_}{_}(x)(n) => B.weigh(x) * 0 + n })

let main: int = run((module Ints: BAG))
    |};

  (* Test 215: A linear abstract type of higher kind. The type of the
    module is an alias behind a seal, or a data type *)
  run_test
    ~name: "Module as a value: linear abstract type of higher kind"
    ~expected: 22
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

signature STACK = sig
  type lin t: type -> type
  val empty{a}(): t(a)
  val push{a}(x: a)(s: t(a)): t(a)
  val size{a}(s: t(a)): int
end

module Counted: STACK = struct
  type t(a: type) = tuple(list(a))(int)
  let empty{a}(): t(a) = mk_tuple{list(a)}{int}(nil{a})(0)
  let push{a}(x: a)(s: t(a)): t(a) =
    match s with
    { mk_tuple{_}{_}(xs)(n) => mk_tuple{list(a)}{int}(cons{a}(x)(xs))(n + 1)
    }
  let size{a}(s: t(a)): int =
    match s with { mk_tuple{_}{_}(xs)(n) => n }
end

module Plain = struct
  data lin t: type -> type where
    { st: {a} list(a) -> t(a)
    }
  let empty{a}(): t(a) = st{a}(nil{a})
  let push{a}(x: a)(s: t(a)): t(a) =
    match s with { st{_}(xs) => st{a}(cons{a}(x)(xs)) }
  let count{a}(xs: list(a)): int =
    match xs with { nil{_} => 0; cons{_}(x)(rest) => 10 + count{a}(rest) }
  let size{a}(s: t(a)): int =
    match s with { st{_}(xs) => count{a}(xs) }
end

let use(s: (module STACK)): int =
  let module S = (val s: STACK) in
  S.size{int}(S.push{int}(1)(S.push{int}(2)(S.empty{int}())))

let main: int = use((module Counted: STACK)) + use((module Plain: STACK))
    |};

  (* Test 216: A module that is opened from a value is packed again, at a
    signature with fewer values. A second module of the same name is
    opened inside *)
  run_test
    ~name: "Module as a value: packed again, and a name opened twice"
    ~expected: 6
    {|
signature COUNTER = sig
  type t
  val init(): t
  val step(c: t): t
  val read(c: t): int
end

signature READER = sig
  type t
  val init(): t
  val read(c: t): int
end

module Twos: COUNTER = struct
  type t = int
  let init(): int = 2
  let step(c: int): int = c + 2
  let read(c: int): int = c
end

let reader(c: (module COUNTER)): (module READER) =
  let module C = (val c: COUNTER) in
  (module C: READER)

let main: int =
  let c = (module Twos: COUNTER) in
  let module C = (val c: COUNTER) in
  let outer = C.read(C.step(C.init())) in
  let module C = (val reader(c): READER) in
  outer + C.read(C.init())
    |};

  (* Test 217: Values without parameters are in the module that is a value
    as they are when it is made. The signature says {a} where the module
    says {lin a}: the function that calls the value is of the signature *)
  run_test
    ~name: "Module as a value: constants, and the bounds of type parameters"
    ~expected: 14
    {|
signature CONSTS = sig
  type t
  val origin: t
  val five: int
  val same{a}(x: a): a
  val hold{lin a}(x: a)(n: int): a
  val read(x: t): int
end

module M = struct
  type t = int
  let origin: int = 8
  let five: int = 5
  let same{lin a}(x: a): a = x
  let hold{lin a}(x: a)(n: int): a = x
  let read(x: int): int = x
end

let run(p: (module CONSTS)): int =
  let module C = (val p: CONSTS) in
  C.same{int}(C.five) + C.read(C.same{C.t}(C.origin)) + C.hold{int}(1)(2)

let main: int = run((module M: CONSTS))
    |};

  (* Test 218: The type of such values in the signature of another module,
    a functor that packs its parameter, and a module that stands for
    another one *)
  run_test
    ~name: "Module as a value: in a signature, of a parameter, of a module alias"
    ~expected: 5
    {|
signature COUNTER = sig
  type t
  val init(): t
  val read(c: t): int
end

module Ones: COUNTER = struct
  type t = int
  let init(): int = 1
  let read(c: int): int = c
end

module Twos = struct
  type t = int
  let init(): int = 2
  let read(c: int): int = c
end

module Shelf: sig
  val ones(): (module COUNTER)
end = struct
  let ones(): (module COUNTER) = (module Ones: COUNTER)
end

module Wrap = functor (X: COUNTER) => struct
  let it(): (module COUNTER) = (module X: COUNTER)
end

module Inner = struct
  module Deep = Twos
end

module Other = Inner.Deep
module W = Wrap(Twos)

let run(c: (module COUNTER)): int =
  let module C = (val c: COUNTER) in
  C.read(C.init())

let main: int =
  run(Shelf.ones()) + run(W.it()) + run((module Other: COUNTER))
    |};

  (* Test 219: A signature at one of its two abstract types, at both in
    either order, and at a type of higher kind *)
  run_test
    ~name: "Module as a value: a signature at some of its types"
    ~expected: 48
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

signature MAP = sig
  type key
  type t
  val empty(): t
  val add(m: t)(k: key)(v: int): t
  val find(m: t)(k: key): int
end

data entry: type where
  { none: entry
  ; some: int -> int -> entry -> entry
  }

module IntMap = struct
  type key = int
  type t = entry
  let empty(): entry = none
  let add(m: entry)(k: int)(v: int): entry = some(k)(v)(m)
  let find(m: entry)(k: int): int =
    match m with
    { none => 0
    ; some(k2)(v)(rest) => if(k == k2) then v else find(rest)(k)
    }
end

let lookup{k}(p: (module MAP with type key = k))(a: k)(b: k): int =
  let module M = (val p: MAP with type key = k) in
  let m = M.add(M.add(M.empty())(a)(40))(b)(2) in
  M.find(m)(a) + M.find(m)(b)

let first(p: (module MAP with type t = entry with type key = int)): int =
  let module M = (val p: MAP with type key = int with type t = entry) in
  match M.add(M.empty())(1)(2) with
  { none => 0
  ; some(k)(v)(rest) => k + v
  }

signature SEQ = sig
  type t: type -> type
  val single{a}(x: a): t(a)
  val length{a}(xs: t(a)): int
end

module Lists = struct
  type t(a: type) = list(a)
  let single{a}(x: a): list(a) = cons{a}(x)(nil{a})
  let length{a}(xs: list(a)): int =
    match xs with { nil{_} => 0; cons{_}(x)(rest) => 1 + length{a}(rest) }
end

let grow(p: (module SEQ with type t = list)): int =
  let module S = (val p: SEQ with type t = list) in
  S.length{int}(cons{int}(1)(cons{int}(2)(S.single{int}(3))))

let main: int =
  lookup{int}((module IntMap: MAP with type key = int))(1)(2)
  + first((module IntMap: MAP with type key = int with type t = entry))
  + grow((module Lists: SEQ with type t = list))
    |};

  (* Test 220: do on a module that is opened from a value: a monad that is
    chosen when the program runs. The carriers are a type of functions and
    the identity, with no data type around them *)
  run_test
    ~name: "Module as a value: a monad chosen at run time, with do"
    ~expected: 242
    {|
signature RUNNER = sig
  type m: type -> type
  val return{a}(x: a): m(a)
  val bind{a}{b}(x: m(a))(f: a -> m(b)): m(b)
  val ask: m(int)
  val run(x: m(int))(e: int): int
end

module Reader = struct
  type m(a: type) = int -> a
  let return{a}(x: a): int -> a = fun(e: int) => x
  let bind{a}{b}(x: int -> a)(f: a -> int -> b): int -> b =
    fun(e: int) => f(x(e))(e)
  let ask: int -> int = fun(e: int) => e
  let run(x: int -> int)(e: int): int = x(e)
end

module Identity = struct
  type m(a: type) = a
  let return{a}(x: a): a = x
  let bind{a}{b}(x: a)(f: a -> b): b = f(x)
  let ask: int = 100
  let run(x: int)(e: int): int = x
end

let twice(p: (module RUNNER))(e: int): int =
  let module M = (val p: RUNNER) in
  M.run(do M {
    let! a = M.ask in
    let! b = M.ask in
    return! a + b
  })(e)

let choose(n: int): (module RUNNER) =
  if(n == 0) then (module Reader: RUNNER) else (module Identity: RUNNER)

let main: int = twice(choose(0))(21) + twice(choose(1))(0)
    |};

  (* Test 221: A signature inside a module: the type of its modules as
    values is a type of that module. A definition outside has a value of
    it without a name for the type *)
  run_test
    ~name: "Module as a value: signature inside a module"
    ~expected: 9
    {|
module Shapes = struct
  signature SHAPE = sig
    type t
    val make(n: int): t
    val area(s: t): int
  end

  module Square: SHAPE = struct
    type t = int
    let make(n: int): int = n
    let area(s: int): int = s * s
  end

  let square(): (module SHAPE) = (module Square: SHAPE)

  let area_of(s: (module SHAPE))(n: int): int =
    let module S = (val s: SHAPE) in
    S.area(S.make(n))
end

let main: int =
  let s = Shapes.square() in
  Shapes.area_of(s)(3)
    |};

  (* Test 222: At a linear type such a value is linear, like data at a
    linear type: where an alias for its type is declared, and where it is
    the first parameter of a value of another signature *)
  run_test
    ~name: "Module as a value: at a linear type"
    ~expected: 6
    {|
data lin cell: type where
  { c: int -> cell
  }

signature HOLDER = sig
  type lin t
  val read(x: t): int
end

module Cells = struct
  type t = cell
  let read(x: cell): int = match x with { c(n) => n }
end

type holder = (module HOLDER with type t = cell)

signature USER = sig
  val use(h: holder)(x: cell): int
end

module U = struct
  let use(h: holder)(x: cell): int =
    let module H = (val h: HOLDER with type t = cell) in
    H.read(x)
end

let main: int =
  let h: holder = (module Cells: HOLDER with type t = cell) in
  let module V = (val (module U: USER): USER) in
  V.use(h)(c(6))
    |};

  (* Test 223: An abstract type of an opened module is known in the term
    that opens it only *)
  run_reject_test
    ~name: "Reject: type of an opened module leaves its term"
    ~code: "E0340" ~line: 17
    {|
signature COUNTER = sig
  type t
  val init(): t
  val read(c: t): int
end

module Ones: COUNTER = struct
  type t = int
  let init(): int = 0
  let read(c: int): int = c
end

let main: int =
  let x =
    let module C = (val (module Ones: COUNTER): COUNTER) in
    C.init() in
  0
    |};

  run_reject_test
    ~name: "Reject: value of a linear type of an opened module used twice"
    ~code: "E0401" ~line: 16
    {|
signature CELL = sig
  type lin t
  val make(n: int): t
  val close(x: t): int
end

module Plain = struct
  type t = int
  let make(n: int): int = n
  let close(x: int): int = x
end

let run(p: (module CELL)): int =
  let module C = (val p: CELL) in
  let x = C.make(1) in
  C.close(x) + C.close(x)

let main: int = run((module Plain: CELL))
    |};

  run_reject_test
    ~name: "Reject: value of an opened module that holds a linear value, used twice"
    ~code: "E0401" ~line: 18
    {|
signature CELL = sig
  type lin t
  val make(n: int): t
  val add(x: t)(n: int): t
  val close(x: t): int
end

module Plain = struct
  type t = int
  let make(n: int): int = n
  let add(x: int)(n: int): int = x + n
  let close(x: int): int = x
end

let run(p: (module CELL)): int =
  let module C = (val p: CELL) in
  let later = C.add(C.make(1)) in
  C.close(later(5)) + C.close(later(6))

let main: int = run((module Plain: CELL))
    |};

  (* Test 226: The types of the module are those that the signature is
    said to be at *)
  run_reject_test
    ~name: "Reject: module at another type than its own"
    ~code: "E0308" ~line: 13
    {|
signature ORDERED = sig
  type t
  val less(x: t)(y: t): bool
end

module IntOrder = struct
  type t = int
  let less(x: int)(y: int): bool = x < y
end

let main: int =
  let o = (module IntOrder: ORDERED with type t = bool) in
  0
    |};

  run_reject_test
    ~name: "Reject: signature says {lin a}, module says {a}"
    ~code: "E0411" ~line: 11
    {|
signature ID = sig
  val same{lin a}(x: a): a
end

module M = struct
  let same{a}(x: a): a = x
end

let main: int =
  let module I = (val (module M: ID): ID) in
  I.same{int}(3)
    |};

  run_reject_test
    ~name: "Reject: linear type of a module for an unrestricted abstract type"
    ~code: "E0411" ~line: 17
    {|
data lin cell: type where
  { c: int -> cell
  }

signature HOLDER = sig
  type t
  val read(x: t): int
end

module Cells = struct
  type t = cell
  let read(x: cell): int = match x with { c(n) => n }
end

let main: int =
  let h = (module Cells: HOLDER) in
  0
    |};

  run_reject_test
    ~name: "Reject: module without a value of the signature"
    ~code: "E0524" ~line: 14
    ~shows: ["the module M has no value step"]
    {|
signature COUNTER = sig
  type t
  val init(): t
  val step(c: t): t
end

module M = struct
  type t = int
  let init(): int = 0
end

let main: int =
  let p = (module M: COUNTER) in
  0
    |};

  run_reject_test
    ~name: "Reject: module without a type of the signature"
    ~code: "E0524" ~line: 13
    ~shows: ["the module M has no type t"]
    {|
signature COUNTER = sig
  type t
  val init(): t
end

module M = struct
  let t: int = 0
  let init(): int = 0
end

let main: int =
  let p = (module M: COUNTER) in
  0
    |};

  run_reject_test
    ~name: "Reject: value of a module at another type than the signature says"
    ~code: "E0308" ~line: 15
    {|
signature COUNTER = sig
  type t
  val init(): t
  val read(c: t): int
end

module M = struct
  type t = int
  let init(): int = 0
  let read(c: int): bool = true
end

let main: int =
  let p = (module M: COUNTER) in
  0
    |};

  (* Test 232: A signature with a data type is one for modules, not the
    type of a value: the data type would be local to the term that opens
    the module. It is looked at only when it is used so *)
  run_reject_test
    ~name: "Reject: signature with a data type as the type of a value"
    ~code: "E0522" ~line: 12
    ~shows: ["it declares the type shape"]
    {|
signature SHAPES = sig
  data shape: type where { circle: int -> shape }
  val area(s: shape): int
end

module M: SHAPES = struct
  data shape: type where { circle: int -> shape }
  let area(s: shape): int = match s with { circle(r) => r }
end

let pack(): (module SHAPES) = (module M: SHAPES)

let main: int = 0
    |};

  run_reject_test
    ~name: "Reject: signature of a functor as the type of a value"
    ~code: "E0522" ~line: 10
    ~shows: ["it is the signature of a functor"]
    {|
signature BASE = sig
  type t
end

signature MAKER = functor (B: BASE) -> sig
  val id(x: B.t): B.t
end

let run(p: (module MAKER)): int = 0

let main: int = 0
    |};

  run_reject_test
    ~name: "Reject: signature with a module as the type of a value"
    ~code: "E0522" ~line: 8
    ~shows: ["it has the module Inner"]
    {|
signature NESTED = sig
  module Inner: sig
    val one: int
  end
end

let run(p: (module NESTED)): int = 0

let main: int = 0
    |};

  run_reject_test
    ~name: "Reject: signature whose value names its manifest type without arguments"
    ~code: "E0522" ~line: 17
    ~shows: ["it mentions its type t without all the arguments"]
    {|
data tagged: (type -> type) -> type where
  { tag: {g: type -> type} g(int) -> tagged(g)
  }

signature S = sig
  type t(a: type) = int
  val get(): tagged(t)
end

module M: S = struct
  type t(a: type) = int
  let get(): tagged(t) = tag{t}(5)
end

let main: int =
  let p = (module M: S) in
  0
    |};

  (* Test 236: An opened module has what its signature says, also if a
    module of its name around it has more *)
  run_reject_test
    ~name: "Reject: value that the signature of an opened module does not have"
    ~code: "E0521" ~line: 17
    {|
signature COUNTER = sig
  type t
  val init(): t
  val read(c: t): int
end

module C = struct
  type t = int
  let init(): int = 0
  let read(c: int): int = c
  let extra(): int = 5
end

let main: int =
  let module C = (val (module C: COUNTER): COUNTER) in
  C.read(C.init()) + C.extra()
    |};

  run_reject_test
    ~name: "Reject: value of an opened module after another of its name is opened"
    ~code: "E0521" ~line: 25
    {|
signature COUNTER = sig
  type t
  val init(): t
  val step(c: t): t
  val read(c: t): int
end

signature READER = sig
  type t
  val init(): t
  val read(c: t): int
end

module Twos = struct
  type t = int
  let init(): int = 2
  let step(c: int): int = c + 2
  let read(c: int): int = c
end

let main: int =
  let module C = (val (module Twos: COUNTER): COUNTER) in
  let module C = (val (module Twos: READER): READER) in
  C.read(C.step(C.init()))
    |};

  run_reject_test
    ~name: "Reject: type of an opened module after another of its name is opened"
    ~code: "E0521" ~line: 25
    {|
signature COUNTER = sig
  type t
  type same = t
  val init(): t
  val read(c: t): int
end

signature READER = sig
  type t
  val init(): t
  val read(c: t): int
end

module Twos = struct
  type t = int
  type same = int
  let init(): int = 2
  let read(c: int): int = c
end

let main: int =
  let module C = (val (module Twos: COUNTER): COUNTER) in
  let module C = (val (module Twos: READER): READER) in
  let x: C.same = C.init() in
  C.read(x)
    |};

  run_reject_test
    ~name: "Reject: signature at a type that is not one of its abstract types"
    ~code: "E0523" ~line: 8
    {|
signature COUNTER = sig
  type t
  type many = t
  val init(): t
end

let run(p: (module COUNTER with type many = int)): int = 0

let main: int = 0
    |};

  (* Test 240: The types of two signatures are two types, whatever the
    signatures say *)
  run_reject_test
    ~name: "Reject: module of one signature opened as one of another"
    ~code: "E0308" ~line: 21
    ~shows: ["expected (module COUNTER), found (module READER)"]
    {|
signature COUNTER = sig
  type t
  val init(): t
  val read(c: t): int
end

signature READER = sig
  type t
  val init(): t
  val read(c: t): int
end

module M = struct
  type t = int
  let init(): int = 0
  let read(c: int): int = c
end

let main: int =
  let module C = (val (module M: READER): COUNTER) in
  C.read(C.init())
    |};

  (* Test 241: and each application of a functor has its own, for a
    signature of its body *)
  run_reject_test
    ~name: "Reject: module as a value of one application of a functor in another"
    ~code: "E0308" ~line: 37
    ~shows: ["expected B.(module COUNTER), found A.(module COUNTER)"]
    {|
signature BASE = sig
  val start: int
end

module Make = functor (B: BASE) => struct
  signature COUNTER = sig
    type t
    val init(): t
    val read(c: t): int
  end

  module Here = struct
    type t = int
    let init(): int = B.start
    let read(c: int): int = c
  end

  let it(): (module COUNTER) = (module Here: COUNTER)

  let run(c: (module COUNTER)): int =
    let module C = (val c: COUNTER) in
    C.read(C.init())
end

module One = struct
  let start: int = 1
end

module Two = struct
  let start: int = 2
end

module A = Make(One)
module B = Make(Two)

let main: int = A.run(A.it()) + B.run(A.it())
    |};

  run_reject_test
    ~name: "Reject: module as a value of a signature that is not in scope"
    ~code: "E0206" ~line: 11
    ~shows: ["Unbound signature: NOPE"; "help: did you mean `NODE`?"]
    {|
module M = struct
  let x: int = 1
end

signature NODE = sig
  val x: int
end

let main: int =
  let p = (module M: NOPE) in
  0
    |};

  (* Test 243: A fault that these values met and that did not need them: a
    data type with a field of a ∀ type, bound by a let with another let
    before its match. Focus then takes the declaration of the type itself,
    with the ∀ type and not what monomorphization made of it *)
  run_test
    ~name: "Field of a ∀ type in a value that a let binds"
    ~expected: 24
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data box: type where
  { pack: ({a} a -> a) -> box
  }

let main: int =
  let p: box = (let v: box = pack(fun{a}(x: a) => x) in v) in
  let y = some{int}(21) in
  match p with
  { pack(f) => match y with { none{_} => f{int}(3); some{_}(k) => f{int}(3) + k }
  }
    |};

  (* Test 244: the same with a type parameter of the data type in the ∀
    type *)
  run_test
    ~name: "Field of a ∀ type over a type parameter in a value that a let binds"
    ~expected: 24
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data box: (type -> type) -> type where
  { pack: {m: type -> type} ({a} a -> m(a)) -> box(m)
  }

let main: int =
  let p: box(option) =
    (let v: box(option) = pack{option}(fun{a}(x: a) => some{a}(x)) in v) in
  let y = some{int}(21) in
  match p with
  { pack{m}(f) =>
      match f{int}(3) with
      { none{_} => 0
      ; some{_}(n) => match y with { none{_} => n; some{_}(k) => n + k }
      }
  }
    |};

  (* Test 245: with a type parameter that is a ∀ type itself *)
  run_test
    ~name: "Field of a ∀ type over a ∀ type in a value that a let binds"
    ~expected: 24
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data box: type -> type where
  { pack: {t} ({b} b -> t) -> box(t)
  }

let main: int =
  let p: box({c} c -> c) =
    (let v: box({c} c -> c) =
       pack{{c} c -> c}(fun{b}(y: b) => fun{c}(x: c) => x) in v) in
  let y = some{int}(21) in
  match p with
  { pack{t}(f) =>
      let g: {c} c -> c = f{unit}(()) in
      match y with { none{_} => g{int}(3); some{_}(k) => g{int}(3) + k }
  }
    |};

  (* Test 246: and with a type that the constructor hides *)
  run_test
    ~name: "Field of a ∀ type over a hidden type in a value that a let binds"
    ~expected: 24
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data box: type where
  { pack: {m: type -> type} ({a} a -> m(a)) -> ({a} m(a) -> a -> a) -> box
  }

let get{a}(o: option(a))(d: a): a =
  match o with { none{_} => d; some{_}(x) => x }

let main: int =
  let p: box =
    (let v: box = pack{option}(fun{a}(x: a) => some{a}(x))
       (fun{a}(o: option(a))(d: a) => get{a}(o)(d)) in v) in
  let y = some{int}(21) in
  match p with
  { pack{m}(f)(g) =>
      match y with { none{_} => 0; some{_}(k) => g{int}(f{int}(3))(0) + k }
  }
    |};

  (* Test 247: A value specification begins with val, not with let as a
    definition does *)
  run_reject_test
    ~name: "Reject: value specification that begins with let"
    ~code: "E0110" ~line: 3
    ~shows: ["Syntax error: `let` is not expected here";
             "--> file 1:3:3"; "3 |   let f(x: int): int"; "  |   ^^^"]
    {|
signature S = sig
  let f(x: int): int
end

let main: int = 0
    |};

  (* Test 248: Every definition that is wrong is reported, in the order of
    the source: one whose body names nothing that is bound, and two of a
    module that do not check. Each report names its definition. *)
  run_reject_test
    ~name: "Reject: three definitions, each with an error"
    ~code: "E0201" ~line: 10 ~more: ["E0308"; "E0314"]
    ~shows: ["--> file 1:10:29, in length"; "help: did you mean `length`?";
             "--> file 1:14:28, in Counter.next";
             "---- the declared result type";
             "--> file 1:15:28, in Counter.twice";
             "too many arguments: `next` takes 1, but 2 are passed";
             "note: after 1 argument the result has type bool"]
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let length{a}(xs: list(a)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => 1 + lenght{a}(rest)
  }

module Counter = struct
  let next(c: int): bool = c + 1
  let twice(c: int): int = next(c)(c)
end

let main: int = length{int}(nil{int})
    |};

  (* Test 249: A name that is not bound, with the name that is likely
    meant: a value, a module, a type and a constructor of a module *)
  run_reject_test
    ~name: "Reject: misspelled names"
    ~code: "E0201" ~line: 15 ~more: ["E0205"; "E0203"; "E0202"]
    ~shows: ["Unbound name: Shapes.aera";
             " ^^^^^^^^^^^\n   = help: did you mean `Shapes.area`?";
             "Unbound module: Shpes"; "did you mean `Shapes`?";
             "Unbound type: Shapes.shap"; "did you mean `Shapes.shape`?";
             "Unbound constructor in a pattern: Shapes.circl";
             " ^^^^^^^^^^^^\n   = help: did you mean `Shapes.circle`?"]
    {|
module Shapes = struct
  data shape: type where
    { circle: int -> shape
    ; square: int -> shape
    }

  let area(s: shape): int =
    match s with
    { circle(r) => 3 * r * r
    ; square(a) => a * a
    }
end

let one(s: Shapes.shape): int = Shapes.aera(s)
let two(n: int): Shapes.shape = Shpes.circle(n)
let three(n: int): int =
  let s: Shapes.shap = Shapes.circle(n) in
  Shapes.area(s)
let four(s: Shapes.shape): int =
  match s with
  { Shapes.circl(r) => r
  ; Shapes.square(a) => a
  }

let main: int = 0
    |};

  (* Test 250: An error of the lexer is at the place where the token
    begins *)
  run_reject_test
    ~name: "Reject: string that is not closed"
    ~code: "E0103" ~line: 3
    ~shows: ["Unterminated string"; "--> file 1:3:11"]
    {|
let main: int =
  let s = "abc in
  0
    |};

  (* Test 251: A string literal is at the place where it opens *)
  run_reject_test
    ~name: "Reject: string literal without the module Str"
    ~code: "E0604" ~line: 3
    ~shows: ["--> file 1:3:3, in main"; "3 |   \"abc\" + 1\n  |   ^^^^^"]
    {|
let main: int =
  "abc" + 1
    |};

  (* Test 252: What is wrong with a definition of a module is reported, and
    then what stops the checking of the module: it does not match its
    signature. That is at the definition in the structure. *)
  run_reject_test
    ~name: "Reject: definition of a sealed module at another type than specified"
    ~code: "E0308" ~line: 10 ~more: ["E0503"]
    ~shows: ["in Counter.next"; "--> file 1:10:7, in next"]
    {|
module Counter: sig
  type t
  val make(): t
  val next(c: t): t
  val read(c: t): int
end = struct
  type t = int
  let make(): int = 0
  let next(c: int): bool = c + 1
  let read(c: int): int = c
end

let main: int = Counter.read(Counter.next(Counter.make()))
    |};

  (* Test 253: What a structure lacks is reported at the module *)
  run_reject_test
    ~name: "Reject: structure without a value of its signature"
    ~code: "E0502" ~line: 2
    ~shows: ["--> file 1:2:1, in M"]
    {|
module M: sig
  val x: int
  val y: int
end = struct
  let x: int = 1
end

let main: int = M.x
    |};

  (* Test 254: A stage that fails on a program that was accepted *)
  run_fault_test ~name: "A fault of a stage is reported as one of the compiler";

  (* Test 255: The type check accepts a definition that calls itself at an
    ever larger type; that it cannot be compiled shows when the program is
    laid out for main *)
  run_check_test
    ~name: "Checks without compiling: a definition that cannot be monomorphized"
    ~front: [] ~whole: ["E0710"]
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let depth{a}(x: a)(n: int): int =
  if(n == 0) then 0
  else 1 + depth{list(a)}(cons{a}(x)(nil{a}))(n - 1)

let main: int = depth{int}(0)(3)
    |};

  (* Test 256: Files without a main are checked as far as their definitions
    go: that there is no main is no error then *)
  run_check_test
    ~name: "Checks without compiling: no main"
    ~front: [] ~whole: []
    {|
let double(n: int): int = n + n

let twice(n: int): int = double(double(n))
    |};

  (* Test 257 *)
  run_json_test ~name: "JSON as text and from text";

  (* Test 258 *)
  run_server_test ~name: "Language server: a session";

  (* Test 259: In the functor the types of pick are abstract. Applied, they
    are a data type, and pick can be called in types. *)
  run_test
    ~name: "Promoted function of a functor, at a manifest type of its argument"
    ~expected: 42
    {|
signature INDEX = sig
  type t: type
end

module Nat = struct
  data nat: type where
    { zero: nat
    ; succ: nat -> nat
    }

  type t = nat
end

module Second = functor (X: INDEX) => struct
  let pick(m: X.t)(n: X.t): X.t = n
end

module S = Second(Nat)

data vec: type -> Nat.nat -> type where
  { nil: {a} vec(a)(Nat.zero)
  ; cons: {a}{n: Nat.nat} a -> vec(a)(n) -> vec(a)(Nat.succ(n))
  }

let keep{a}{m: Nat.nat}{n: Nat.nat}(xs: vec(a)(m))(ys: vec(a)(n)): vec(a)(S.pick(m)(n)) = ys

let head{a}{n: Nat.nat}(v: vec(a)(Nat.succ(n))): a =
  match v with
  { cons(x)(rest) => x
  }

let main: int =
  let xs = nil{int} in
  let ys = cons{int}{Nat.zero}(42)(nil{int}) in
  head{int}{Nat.zero}(keep{int}{Nat.zero}{Nat.succ(Nat.zero)}(xs)(ys))
    |};

  (* Test 260: The block of the cell held the boxes of s before. The field
    of its int and its two fields without argument must not name them any
    more when the dropped cell is erased: the boxes are still in use. *)
  run_test
    ~name: "Unfold into a block that held values still in use"
    ~expected: 221015321
    {|
data box: type where
  { mk: int -> box
  }

data three: type where
  { mk3: box -> box -> box -> three
  }

data cell: type where
  { c: int -> cell
  }

data outer: type where
  { o: cell -> outer
  }

data ilist: type where
  { inil: ilist
  ; icons: int -> ilist -> ilist
  }

let unbox(b: box): int = match b with { mk(n) => n }

let size(h: outer): int = 0

let churn(i: int)(acc: ilist): ilist =
  if(i == 0) then acc else churn(i - 1)(icons(i + 100)(acc))

let total(xs: ilist)(acc: int): int =
  match xs with
  { inil => acc
  ; icons(x)(rest) => total(rest)(acc + x)
  }

let build(x: int)(d: dest(outer)): unit =
  let (dc) = d @ o in
  let (di) = dc @ c in
  fill(di)(x)

let get(s: three)(t: three)(x: int): int =
  let mk3(a1)(b1)(c1) = s in
  let mk3(a)(b)(c) = t in
  let r = update alloc{outer}() with { (d) => build(x)(d) } in
  let n = size(finalize(r)) in
  let k = total(churn(20)(inil))(0) in
  n + unbox(a) + (unbox(b) * 10) + (unbox(c) * 100)
    + ((unbox(a1) + unbox(b1) + unbox(c1)) * 1000) + (k * 100000)

let main: int =
  get(mk3(mk(4))(mk(5))(mk(6)))(mk3(mk(1))(mk(2))(mk(3)))(5)
    |};

  (* Test 261: The closure has two blocks, and is shared at its first
    call. The second block has to count as shared then too: else it is
    given back, and the frame of the call in the body takes it. *)
  run_test
    ~name: "Shared closure with more values than a block holds"
    ~expected: 8643
    {|
data ilist: type where
  { inil: ilist
  ; icons: int -> ilist -> ilist
  }

let churn(i: int)(acc: ilist): ilist =
  if(i == 0) then acc else churn(i - 1)(icons(i + 100)(acc))

let total(xs: ilist)(acc: int): int =
  match xs with
  { inil => acc
  ; icons(x)(rest) => total(rest)(acc + x)
  }

let iterate(n: int)(f: int -> int)(x: int): int =
  if(n == 0) then x else iterate(n - 1)(f)(f(x))

let num(n: int)(acc: int): int =
  if(n == 0) then acc else num(n - 1)(acc + 1)

let main: int =
  let a = num(1)(0) in
  let b = num(2)(18) in
  let c = num(3)(297) in
  let d = num(4)(3996) in
  iterate(2)(fun(x: int) =>
    let s = a + b + c in
    total(churn(5)(inil)
  )(0) - 515 + x + s + d)(1)
    |};

  (* Test 262: The values are read from lists, so the matches stay. With
    three clauses the tag is compared, also for a third constructor that is
    not the usual one; with six there is a table. *)
  run_test
    ~name: "Match dispatch with three and with six clauses"
    ~expected: 631524118
    {|
data shape: type where
  { circle: int -> shape
  ; rect: int -> int -> shape
  ; dot: shape
  }

data day: type where
  { mon: day
  ; tue: day
  ; wed: day
  ; thu: day
  ; fri: day
  ; sat: day
  }

data shapes: type where
  { no_shape: shapes
  ; more_shapes: shape -> shapes -> shapes
  }

data days: type where
  { no_day: days
  ; more_days: day -> days -> days
  }

let areas(xs: shapes)(acc: int): int =
  match xs with
  { no_shape => acc
  ; more_shapes(s)(rest) =>
      match s with
      { circle(r) => areas(rest)(acc + r * 3)
      ; rect(w)(h) => areas(rest)(acc + w * h)
      ; dot => areas(rest)(acc + 100)
      }
  }

let numbers(xs: days)(acc: int): int =
  match xs with
  { no_day => acc
  ; more_days(d)(rest) =>
      match d with
      { mon => numbers(rest)(acc * 10 + 1)
      ; tue => numbers(rest)(acc * 10 + 2)
      ; wed => numbers(rest)(acc * 10 + 3)
      ; thu => numbers(rest)(acc * 10 + 4)
      ; fri => numbers(rest)(acc * 10 + 5)
      ; sat => numbers(rest)(acc * 10 + 6)
      }
  }

let main: int =
  areas(more_shapes(dot)(more_shapes(circle(2))(more_shapes(rect(3)(4))(no_shape))))(0)
  + numbers(more_days(sat)(more_days(wed)(more_days(mon)(more_days(fri)(
      more_days(tue)(more_days(thu)(no_day)))))))(0) * 1000
    |};

  (* Test 263: Nothing reads the unit of the first fill, nor the pair: they
    are not made. What the pair would hold is read afterwards, and b is
    shared where the unit was. *)
  run_test
    ~name: "Values that nothing reads: the unit of a fill, and a pair"
    ~expected: 105056
    {|
data box: type where
  { mk: int -> box
  }

data two: type where
  { mk2: int -> int -> two
  }

data pair: type where
  { both: box -> box -> pair
  }

let unbox(b: box): int = match b with { mk(n) => n }

let work(k: int)(b: box)(d: dest(two)): unit =
  if(k == 0) then
    let (d1, d2) = d @ mk2 in
    let _ = fill(d1)(1) in
    let x = unbox(b) in
    let c = mk(x + 100) in
    let _ = both(b)(c) in
    fill(d2)(x + unbox(b) * 10 + unbox(c) * 1000)
  else
    work(k - 1)(b)(d)

let main: int =
  let r = update alloc{two}() with { (d) => work(1)(mk(5))(d) } in
  match finalize(r) with
  { mk2(p)(q) => p + q
  }
    |};

  (* Test 264 *)
  run_continuation_test ~name: "Axil check: a continuation is linear";

  (* Test 265: Blocks of linear things have no count and are read without
    a test: a value of two blocks, a one-shot function, an object. The
    list is shared meanwhile and takes their blocks again. A pair is
    linear by its argument only, in a method that is used at two types
    and compiled for each. *)
  run_test
    ~name: "Linear values, functions and objects next to shared ones"
    ~expected: 801
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data lin acc: type where
  { acc: int -> int -> int -> list -> acc
  }

code lin counter: type where
  { step: counter -> int -> counter
  ; stop: counter -> int
  }

code swapper: type where
  { swap: {lin a} swapper -> pair(a)(int) -> pair(int)(a)
  }

let upto(n: int)(xs: list): list =
  if(n == 0) then xs else upto(n - 1)(cons(n)(xs))

let sum(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => sum(rest)(s + x)
  }

let total(a: acc): int =
  match a with
  { acc(x)(y)(z)(xs) => x + 2 * y + 3 * z + sum(xs)(0)
  }

let grow(a: acc)(n: int): acc =
  if(n == 0) then a
  else
    match a with
    { acc(x)(y)(z)(xs) => grow(acc(y)(z)(x + y)(cons(z)(xs)))(n - 1)
    }

let later(a: acc)(k: int): int -o int = fun n =o total(a) + n * k

let once(f: int -o int)(n: int): int = f(n)

let count(n: int)(a: acc): counter =
  new counter
  { step(k) => count(n + k)(grow(a)(1))
  ; stop => n + total(a)
  }

let run(c: counter)(i: int): int =
  if(i == 0) then stop(c) else run(step(c)(i))(i - 1)

let turn(): swapper =
  new
  { swap{a}(p) =>
      let mk_pair(x)(n) = p in mk_pair{int}{a}(n + 1)(x)
  }

let work(s: swapper)(i: int)(done: int): int =
  if(i == 0) then done
  else
    let xs = upto(i)(nil) in
    let a = grow(acc(1)(2)(3)(xs))(i) in
    let mk_pair(n)(b) = swap(s)(mk_pair(a)(i)) in
    let mk_pair(m)(ys) = swap(s)(mk_pair(xs)(n)) in
    let f = later(b)(m) in
    let c = count(i)(acc(i)(0)(0)(xs)) in
    work(s)(i - 1)(done + once(f)(i) + run(c)(3) + sum(ys)(0))
    

let main: int = work(turn())(6)(0)
    |};

  (* Test 266: A block that is given back and needed again at once is not
    given back. Calls in a row use one frame: a and xs wait in it, a is
    read meanwhile. The frame of a call becomes the block of a function
    that is shared and dropped: it needs a count, and a 0 beside its
    ints, which the long list at the end reads when it takes the dropped
    blocks. A linear value is built again in its own block. *)
  run_test
    ~name: "Blocks used again: frames of calls in a row, a value rebuilt"
    ~expected: 6454
    {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data lin acc: type where
  { acc: int -> int -> int -> list -> acc
  }

let upto(n: int)(xs: list): list =
  if(n == 0) then xs else upto(n - 1)(cons(n)(xs))

let sum(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => sum(rest)(s + x)
  }

let thrice(a: int)(xs: list)(n: int): int =
  let x = sum(xs)(n) in
  let y = sum(xs)(x + a) in
  let z = sum(xs)(y) in
  a + x + y + z

let adder(a: int)(xs: list): int -> int =
  let s = sum(xs)(a) in
  fun n => a + s + n

let bump(v: acc)(n: int): acc =
  if(n == 0) then v
  else
    match v with
    { acc(x)(y)(z)(xs) => bump(acc(x)(y + n)(z)(xs))(n - 1)
    }

let total(v: acc): int =
  match v with
  { acc(x)(y)(z)(xs) => x + 2 * y + 3 * z + sum(xs)(0)
  }

let work(i: int)(done: int): int =
  if(i == 0) then done
  else
    let xs = upto(i)(nil) in
    let f = adder(i)(xs) in
    let g = adder(i + 1)(xs) in
    let t = thrice(i)(xs)(1) in
    let v = bump(acc(i)(0)(7)(xs))(i) in
    let used = if(i / 2 * 2 == i) then g(1) else 0 in
    work(i - 1)(done + t + f(1) + f(2) + used + total(v))

let main: int = work(7)(0) + sum(upto(100)(nil))(0)
    |};

  (* Test 267 *)
  run_places_test ~name: "The places for values: registers, then words";

  (* Test 268 *)
  run_late_moves_test ~name: "Moves between registers are made late";

  (* Test 269: A value that is copied and matched at once is only read by
    the match: its count stays, and what its blocks hold is shared. The
    function of map and fold holds a list. In heads the other copy is
    used up while the rest goes on, and blocks are taken meanwhile; the
    first list is the root of an alloc, and its values are those of a
    shared function. In first the other copy is dropped or used. The
    value of spread is in two blocks. The long list at the end takes the
    dropped blocks. *)
  run_test
    ~name: "A copy that is matched at once: a function called, a list, a wide value"
    ~expected: 39493
    {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data wide: type where
  { wide: int -> list -> int -> list -> list -> wide
  }

let upto(n: int)(xs: list): list =
  if(n == 0) then xs else upto(n - 1)(cons(n)(xs))

let sum(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => sum(rest)(s + x)
  }

let map(f: int -> int)(xs: list): list =
  match xs with
  { nil => nil
  ; cons(x)(rest) => cons(f(x))(map(f)(rest))
  }

let fold(f: int -> int -> int)(xs: list)(z: int): int =
  match xs with
  { nil => z
  ; cons(x)(rest) => f(x)(fold(f)(rest)(z))
  }

let plus(ys: list): int -> int = fun x => x + sum(ys)(0)

let scaled(ys: list): int -> int -> int =
  fun x => fun a => a + x * sum(ys)(0)

let heads(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => heads(rest)(s + x * sum(upto(2)(xs))(0))
  }

let first(xs: list)(keep: int): int =
  match xs with
  { nil => 0
  ; cons(x)(rest) => if(keep == 0) then x else x + sum(xs)(0)
  }

let spread(w: wide)(n: int): int =
  match w with
  { wide(a)(xs)(b)(ys)(zs) =>
      if(n == 0) then a + b + sum(xs)(0) + sum(zs)(0)
      else a * sum(ys)(0) + spread(w)(n - 1)
  }

let made(xs: list): list =
  let r = update alloc{list}() with { (d) => fill(d)(xs) } in
  finalize(r)

let work(i: int)(done: int): int =
  if(i == 0) then done
  else
    let xs = upto(i)(nil) in
    let f = plus(xs) in
    let ys = map(f)(xs) in
    let g = scaled(ys) in
    let w = wide(i)(xs)(2)(ys)(upto(3)(nil)) in
    work(i - 1)(done + fold(g)(xs)(f(1)) + heads(made(ys))(0)
      + first(xs)(i - i / 2 * 2) + first(ys)(0) + spread(w)(i))

let main: int = work(6)(0) + sum(upto(100)(nil))(0)
    |};

  (* Test 270 *)
  run_lent_test ~name: "Which copy is lent to a match";

  (* Test 271: 7 * 10 + 7, then 100 + 3 * 100, then 9 + 11 + 13 + 15 *)
  run_lent_axil_test
    ~name: "A lent match in Axil: the root of an alloc, one of three copies"
    ~expected: 525;

  (* Test 272: A function value is its closure: no block for the thunk
    around it. Functions are made and called per element (sum_k, tower),
    kept in fields and shared there, dropped without a call (skip), made
    without anything to hold (twice), linear (after, run), and filled
    into an alloc (rooted). In through a linear value is matched and a
    function passed on: its block is not kept for the thunk. The long
    list at the end takes the dropped blocks. *)
  run_test
    ~name: "Function values: made per element, in fields, dropped, linear, in an alloc"
    ~expected: 6618
    {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data funs: type where
  { none: funs
  ; more: (int -> int) -> funs -> funs
  }

code lin counter: type where
  { step: counter -> int -> counter
  ; stop: counter -> int
  }

let upto(n: int)(xs: list): list =
  if(n == 0) then xs else upto(n - 1)(cons(n)(xs))

let sum(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => sum(rest)(s + x)
  }

let sum_k(xs: list)(k: int -> int): int =
  match xs with
  { nil => k(0)
  ; cons(x)(rest) => sum_k(rest)(fun(s: int) => k(s + x))
  }

let adders(n: int)(ys: list)(fs: funs): funs =
  if(n == 0) then fs
  else adders(n - 1)(ys)(more(fun(x: int) => x + n + sum(ys)(0))(fs))

let apply_each(fs: funs)(x: int)(s: int): int =
  match fs with
  { none => s
  ; more(f)(rest) => apply_each(rest)(x)(s + f(x))
  }

let skip(fs: funs)(n: int): funs =
  if(n == 0) then fs
  else
    match fs with
    { none => none
    ; more(f)(rest) => skip(rest)(n - 1)
    }

let twice(f: int -> int)(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => twice(f)(rest)(s + f(f(x)))
  }

let tower(n: int)(f: int -> int): int -> int =
  if(n == 0) then f else tower(n - 1)(fun(x: int) => f(x + n))

let scale(i: int): int -o int = fun x =o x * i

let after(n: int)(f: int -o int)(x: int): int =
  if(n == 0) then f(x) else after(n - 1)(f)(x + n)

let count(n: int): counter =
  new counter
  { step(k) => count(n + k)
  ; stop => n
  }

let run(c: counter)(i: int): int =
  if(i == 0) then stop(c) else run(step(c)(i))(i - 1)

let fill_fun(d: dest(int -> int))(n: int)(xs: list): unit =
  if(n == 0) then fill(d)(fun(x: int) => x + sum(xs)(0))
  else fill_fun(d)(n - 1)(cons(n)(xs))

let rooted(n: int): int =
  let r = update alloc{int -> int}() with { (d) => fill_fun(d)(n)(nil) } in
  let f = finalize(r) in
  f(1) + twice(f)(upto(n)(nil))(0)

data lin cell: type where
  { cell: int -> list -> cell
  }

let cells(n: int)(xs: list)(c: cell): cell =
  if(n == 0) then c
  else
    match c with
    { cell(m)(ys) => cells(n - 1)(xs)(cell(m + n)(xs))
    }

let through(c: cell)(i: int): int =
  let j = i + 1 in
  match c with
  { cell(n)(xs) => twice(fun(x: int) => x + n + j)(xs)(0)
  }

let work(i: int)(done: int): int =
  if(i == 0) then done
  else
    let xs = upto(i)(nil) in
    let fs = adders(i)(xs)(none) in
    work(i - 1)(done + sum_k(xs)(fun(s: int) => s + i)
      + apply_each(fs)(1)(0) + apply_each(skip(fs)(2))(10)(0)
      + twice(fun(x: int) => x + 1)(xs)(0) + tower(i)(fun(x: int) => x * 2)(3)
      + after(i)(scale(i))(1) + run(count(i))(3) + rooted(i)
      + through(cells(i)(xs)(cell(0)(nil)))(i))

let main: int = work(5)(0) + sum(upto(100)(nil))(0)
    |};

  (* Test 273: 1 + 5, + 5, + 1000, * 7, * 7, + 3, + 20 *)
  run_thunk_axil_test
    ~name: "Thunks in Axil: a root at a thunk type, a root in a root, a copy called"
    ~expected: 49562;

  (* Test 274 *)
  run_split_test ~name: "What a let or a new holds is the head of the context";

  (* Test 275 *)
  run_roots_test ~name: "Which matches the root of an alloc can come to";

  (* Test 276: The block of a matched value is the block of the value that
    is built next. Each loop runs on a value of its own and on one that
    is kept, so shared: that one stays as it is. Values stay in their
    fields (rev, step, turn: a value in two blocks, whose tag is in the
    other one), a constructor of another size and tag takes the block
    (grow), an unfold takes it, also that of a linear value, and at
    the root gives it back. nest is entered without a block. The values
    are used more than once and dropped, and a list takes the dropped
    blocks while what they held before is still in use (start): it
    reads their first words. *)
  run_test
    ~name: "Blocks used again at a match: a cell taken and a cell made"
    ~expected: 151755
    {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data state: type where
  { state: int -> int -> list -> state
  }

data shape: type where
  { one: int -> shape
  ; two: int -> list -> shape
  ; three: int -> int -> int -> shape
  }

data wide: type where
  { wide: int -> list -> int -> list -> list -> wide
  ; thin: int -> wide
  }

data lin chain: type where
  { stop: chain
  ; link: int -> chain -> chain
  }

data pair: type -> type where
  { pair: {a} a -> a -> pair(a)
  }

let upto(n: int)(xs: list): list =
  if(n == 0) then xs else upto(n - 1)(cons(n)(xs))

let sum(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => sum(rest)(s + x)
  }

let digest(xs: list)(s: int): int =
  match xs with
  { nil => s
  ; cons(x)(rest) => digest(rest)((s * 3 + x) % 1000003)
  }

let rev(xs: list)(acc: list): list =
  match xs with
  { nil => acc
  ; cons(x)(rest) => rev(rest)(cons(x)(acc))
  }

let inc(xs: list)(acc: list): list =
  match xs with
  { nil => acc
  ; cons(x)(rest) => inc(rest)(cons(x + 1)(acc))
  }

let step(s: state)(n: int): state =
  if(n == 0) then s
  else
    match s with
    { state(a)(b)(xs) => step(state(a + n)(b)(xs))(n - 1)
    }

let total(s: state): int =
  match s with
  { state(a)(b)(xs) => a + 2 * b + sum(xs)(0)
  }

let grow(s: shape)(ys: list)(n: int): shape =
  if(n == 0) then s
  else
    match s with
    { one(a) => grow(two(a + 1)(ys))(ys)(n - 1)
    ; two(a)(xs) => grow(three(a)(7)(9))(ys)(n - 1)
    ; three(a)(b)(c) => grow(one(a + b + c))(ys)(n - 1)
    }

let weigh(s: shape): int =
  match s with
  { one(a) => a
  ; two(a)(xs) => a + 10 * sum(xs)(0)
  ; three(a)(b)(c) => a + 100 * b + 1000 * c
  }

let weighs(s: shape)(n: int)(acc: int): int =
  if(n == 0) then acc else weighs(s)(n - 1)(acc + weigh(s))

--- The last value is dropped as it is: for n = 2 a three whose block held
--- ys where its 7 is now
let burn(s: shape)(ys: list)(n: int): int =
  if(n == 0) then n
  else
    match s with
    { one(a) => burn(two(a + 1)(ys))(ys)(n - 1)
    ; two(a)(xs) => burn(three(a)(7)(9))(ys)(n - 1)
    ; three(a)(b)(c) => burn(one(a + b + c))(ys)(n - 1)
    }

--- The same with a one whose block held ys in a field that it leaves empty
let melt(s: shape)(ys: list)(n: int): int =
  if(n == 0) then n
  else
    match s with
    { one(a) => melt(two(a + 1)(ys))(ys)(n - 1)
    ; two(a)(xs) => melt(one(a + 1))(ys)(n - 1)
    ; three(a)(b)(c) => melt(one(a))(ys)(n - 1)
    }

let turn(w: wide)(n: int): wide =
  if(n == 0) then w
  else
    match w with
    { thin(a) => turn(wide(a)(nil)(a + 1)(nil)(nil))(n - 1)
    ; wide(a)(xs)(b)(ys)(zs) => turn(wide(b)(xs)(a + 1)(zs)(ys))(n - 1)
    }

let span(w: wide): int =
  match w with
  { thin(a) => a
  ; wide(a)(xs)(b)(ys)(zs) =>
      a + 10 * b + sum(xs)(0) + 100 * sum(ys)(0) + 1000 * sum(zs)(0)
  }

let spans(w: wide)(n: int)(acc: int): int =
  if(n == 0) then acc else spans(w)(n - 1)(acc + span(w))

let double_into(xs: list)(d: dest(list)): unit =
  match xs with
  { nil => fill(d)(nil)
  ; cons(x)(rest) =>
      let (dx, ds) = d @ cons in
      let _ = fill(dx)(x * 2) in
      double_into(rest)(ds)
  }

let double(xs: list): list =
  let init = alloc{list}() in
  let r = update init with { (d) => double_into(xs)(d) } in
  finalize(r)

let count(n: int)(c: chain): chain =
  if(n == 0) then c else count(n - 1)(link(n)(c))

let copy_into(c: chain)(d: dest(list)): unit =
  match c with
  { stop => fill(d)(nil)
  ; link(x)(rest) =>
      let (dx, ds) = d @ cons in
      let _ = fill(dx)(x) in
      copy_into(rest)(ds)
  }

let to_list(c: chain): list =
  let init = alloc{list}() in
  let r = update init with { (d) => copy_into(c)(d) } in
  finalize(r)

let first{a}(p: pair(a)): a =
  match p with
  { pair{_}(x)(y) => x
  }

--- Its code is entered with x, y and n, without a block for them
let nest{a}(x: a)(y: a)(n: int): pair(a) =
  let p = pair{a}(y)(x) in
  if(n == 0) then p else nest{a}(first{a}(p))(y)(n - 1)

let tens(p: pair(int)): int =
  match p with
  { pair{_}(a)(b) => 10 * a + b
  }

let sums(p: pair(list)): int =
  match p with
  { pair{_}(a)(b) => 10 * sum(a)(0) + sum(b)(0)
  }

let lists(i: int): int =
  let xs = upto(i + 3)(nil) in
  let r1 = rev(upto(i + 3)(nil))(nil) in
  let r2 = rev(xs)(nil) in
  let r3 = inc(xs)(nil) in
  let r4 = inc(upto(i)(nil))(cons(0)(nil)) in
  digest(r1)(1) + digest(r2)(2) + digest(r3)(3) + digest(r4)(4) + digest(xs)(5)

let states(i: int): int =
  let xs = upto(i)(nil) in
  let s0 = state(i)(5)(xs) in
  let s1 = step(s0)(i) in
  let s2 = step(state(1)(2)(upto(2)(nil)))(i + 1) in
  total(s0) + 3 * total(s1) + 5 * total(s2) + sum(xs)(0)

let shapes(i: int): int =
  let ys = upto(i)(nil) in
  let g = grow(one(i))(ys)(i + 4) in
  let h = grow(two(i)(ys))(ys)(i) in
  weighs(g)(i)(0) + weighs(h)(i + 1)(0) + sum(ys)(0)

let wides(i: int): int =
  let xs = upto(i)(nil) in
  let w0 = wide(i)(xs)(2)(upto(2)(nil))(upto(3)(nil)) in
  let w1 = turn(w0)(3) in
  let w2 = turn(wide(1)(nil)(2)(xs)(nil))(i) in
  let w3 = turn(thin(i))(2) in
  spans(w0)(1)(0) + spans(w1)(3)(0) + spans(w2)(5)(0) + spans(w3)(7)(0)

let dests(i: int): int =
  let xs = upto(i + 1)(nil) in
  let m1 = double(upto(i + 2)(nil)) in
  let m2 = double(xs) in
  let c = to_list(count(i + 2)(stop)) in
  digest(m1)(5) + digest(m2)(6) + digest(c)(7) + digest(c)(8) + digest(xs)(9)

let pairs(i: int): int =
  let xs = upto(i)(nil) in
  tens(nest{int}(i)(i + 1)(i)) + sums(nest{list}(xs)(cons(i)(xs))(0))

let work(i: int)(done: int): int =
  if(i == 0) then done
  else
    work(i - 1)(done + lists(i) + states(i) + shapes(i) + wides(i) + dests(i)
      + pairs(i))

--- Before anything else, so that no blocks wait: burn and melt drop
--- values whose blocks held ys, the next list takes those blocks, and ys
--- is read after that
let start(i: int): int =
  let ys = upto(i)(nil) in
  let a = burn(one(i))(ys)(2) + melt(one(i))(ys)(2) in
  let b = sum(upto(30)(nil))(a) in
  digest(ys)(b % 7)

let main: int = work(3)(start(3))
    |};

  (* Test 277 *)
  run_reuse_test ~name: "Which store takes the block of a match, and what stays";

  (* Test 278: What follows a value that several places go on from is made
    once: after a bound result, after an if or a match in an expression,
    and where the value has a constructor for each place. Every function
    here was a copy of its last line for each way to get there. *)
  run_test
    ~name: "What several places go on with is made once"
    ~expected: 447929
    {|
data shape: type where
  { dot: shape
  ; line: int -> shape
  ; box: int -> int -> shape
  }

data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: nat -> type where
  { vnil: vec(zero)
  ; vcons: {n: nat} int -> vec(n) -> vec(succ(n))
  }

code turn: type where
  { left: turn -> int
  ; right: turn -> int
  }

let shape_of(n: int): shape =
  if(n % 3 == 0) then dot else if(n % 3 == 1) then line(n) else box(n)(n + 1)

--- The recursion keeps these from being inlined: their values are made
--- when the program runs
let pick(n: int)(k: int): shape =
  if(k == 0) then shape_of(n) else pick(n)(k - 1)

let spin(n: int)(k: int): turn =
  if(k == 0) then new turn { left => n + 1 ; right => n * 2 }
  else spin(n)(k - 1)

--- Inlined: a match in the middle of an expression
let area(s: shape): int =
  match s with
  { dot => 1
  ; line(n) => n
  ; box(a)(b) => a * b
  }

--- Three results in a row, each bound and used after the next call
let bound(n: int)(acc: int): int =
  if(n == 0) then acc
  else
    let a = pick(n)(1) in
    let b = pick(n + 1)(1) in
    let c = pick(n + 2)(1) in
    bound(n - 1)((acc * 31 + area(a) * 3 + area(b) * 5 + area(c) * 7 + n)
      % 1000003)

--- Three ints in a row, each from an if, with all that follows after it
let ifs(n: int)(acc: int): int =
  if(n == 0) then acc
  else
    let x = if(n % 2 == 0) then acc + n else acc * 2 in
    let y = if(n % 3 == 0) then x + 7 else x * 3 in
    let z = if(n % 5 == 0) then y + x else y - x in
    ifs(n - 1)((x * 3 + y * 5 + z * 7 + acc + n) % 1000003)

--- A value from an if and one from a match, bound: no object is made for
--- what follows them
let made(s: shape)(n: int)(acc: int): int =
  if(n == 0) then acc + area(s)
  else
    let t =
      if(n % 3 == 0) then dot else if(n % 3 == 1) then line(n) else box(n)(2)
    in
    let u =
      match t with
      { dot => line(acc % 7)
      ; line(k) => box(k)(3)
      ; box(a)(b) => dot
      } in
    made(u)(n - 1)((acc * 17 + area(s) + area(t) * 3 + n) % 1000003)

--- Objects, bound and chosen by an if
let turns(n: int)(acc: int): int =
  if(n == 0) then acc
  else
    let o = spin(n)(1) in
    let p = if(n % 2 == 0) then o else spin(acc % 5)(0) in
    turns(n - 1)((acc * 13 + left(o) + right(p) * 3) % 1000003)

--- A bound result between an unfold and a fill
let fill_from(n: int)(d: dest(list)): unit =
  if(n == 0) then fill(d)(nil)
  else
    let (dx, ds) = d @ cons in
    let s = pick(n)(1) in
    let t = pick(n + 1)(1) in
    let _ = fill(dx)(area(s) + area(t) + n) in
    fill_from(n - 1)(ds)

let built(n: int): list =
  let init = alloc{list}() in
  let r = update init with { (d) => fill_from(n)(d) } in
  finalize(r)

--- A destination that comes out of an if, on one side after a bound result
let fill_rest(n: int)(d: dest(list)): unit =
  if(n == 0) then fill(d)(nil)
  else
    let (dx, ds) = d @ cons in
    let rest =
      if(n % 2 == 0) then (let _ = fill(dx)(n) in ds)
      else (let s = pick(n)(1) in let _ = fill(dx)(area(s) + n) in ds) in
    fill_rest(n - 1)(rest)

let built_rest(n: int): list =
  let init = alloc{list}() in
  let r = update init with { (d) => fill_rest(n)(d) } in
  finalize(r)

let sum(xs: list)(acc: int): int =
  match xs with
  { nil => acc
  ; cons(x)(rest) => sum(rest)((acc * 3 + x) % 1000003)
  }

--- An alloc of an int: its value is boxed until it is read. It is read
--- in what follows bound results, and passed on by an if.
let cell(n: int): int =
  let init = alloc{int}() in
  let r = update init with
    { (d) =>
        let s = pick(n)(1) in
        let t = pick(n + 2)(1) in
        fill(d)(area(s) * 3 + area(t) + n)
    } in
  let u = pick(n + 1)(1) in
  let w = if(n % 2 == 0) then finalize(r) else finalize(r) + 1 in
  let v = pick(n + 3)(1) in
  w + area(u) + area(v) * 2

--- What follows a result of three constructors builds the boxed value
--- into a lack again
let cell_shape(n: int): int =
  let init = alloc{int}() in
  let r = update init with
    { (d) => let _ = fill(d)(n * 3) in pick(n)(1) } in
  let u = pick(n + 1)(1) in
  let v = pick(n + 2)(1) in
  let done = update r with { (s) => () } in
  finalize(done) + area(u) * 5 + area(v)

--- The type of what is left has a variable: such code stays where it is
let total{n: nat}(v: vec(n))(acc: int): int =
  match v with
  { vnil => acc
  ; vcons{k}(x)(rest) =>
      let s = pick(acc % 5)(1) in
      let t = pick(x)(1) in
      total{k}(rest)((acc * 7 + area(s) + area(t) * 2 + x) % 1000003)
  }

--- A bound result is matched at once: each clause is all that is left of
--- what follows it
let weigh(n: int)(acc: int): int =
  if(n == 0) then acc
  else
    let s = pick(n)(1) in
    match s with
    { dot => weigh(n - 1)((acc * 3 + 1) % 1000003)
    ; line(k) => weigh(n - 1)((acc * 5 + k * 7 + n) % 1000003)
    ; box(a)(b) => weigh(n - 1)((acc * 7 + a * b + a + b + n) % 1000003)
    }

let three(a: int): vec(succ(succ(succ(zero)))) =
  vcons{succ(succ(zero))}(a)(vcons{succ(zero)}(a + 1)(vcons{zero}(a + 2)(vnil)))

let main: int =
  let a = bound(7)(1) in
  let b = ifs(7)(a % 100) in
  let c = made(pick(b % 9)(2))(7)(b % 100) in
  let d = turns(7)(c % 100) in
  let e = sum(built(6))(d % 100) in
  let e = sum(built_rest(6))(e % 100) + e in
  let f = cell(e % 50) + cell_shape(e % 40) in
  let g = total{succ(succ(succ(zero)))}(three(f % 10))(f % 100) in
  let h = weigh(7)(g % 100) in
  (a + b * 3 + c * 5 + d * 7 + e * 11 + f * 13 + g * 17 + h * 19) % 1000003
    |};

  (* Test 279 *)
  run_join_test ~name: "Which continuation is a join, and which join a definition";

  (* Test 280 *)
  run_growth_test ~name: "More results or ifs in a row add, not multiply";

  (* Test 281: A destructor with type parameters of its own is compiled
    once for each type it is used at, like a definition. Used at two
    types it stayed as written, and a value at its type parameter could
    not be returned. *)
  run_test
    ~name: "A method with a type parameter, used at several types"
    ~expected: 1623
    {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data pair: type -> type -> type where
  { mk: {a}{b} a -> b -> pair(a)(b)
  }

data lin cell: type where
  { c: int -> cell
  }

data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: nat -> type where
  { vnil: vec(zero)
  ; vcons: {n: nat} int -> vec(n) -> vec(succ(n))
  }

--- Methods with type parameters of their own
code tool: type where
  { keep: {a} tool -> a -> a
  ; both: {a}{b} tool -> a -> b -> pair(a)(b)
  ; once: {lin a} tool -> a -> (a -> int) -> int
  ; sized: {k: nat}{a} tool -> vec(k) -> a -> a
  ; tagged: {a}{k: nat} tool -> a -> vec(k) -> a
  ; never: {a} tool -> a -> int
  }

--- The same with a type parameter of the type beside them
code holder: type -> type where
  { add: {b}{a} holder(b) -> a -> pair(a)(b)
  }

--- The recursion keeps it from being inlined
let pass{a}(x: a)(n: int): a = if(n == 0) then x else pass{a}(x)(n - 1)

let make(n: int): tool =
  new
  { keep{a}(x) => x
  ; both{a}{b}(x)(y) => mk{a}{b}(x)(y)
  ; once{a}(x)(f) => f(x) + n
  ; sized{k}{a}(v)(x) => pass{a}(x)(n)
  ; tagged{a}{k}(x)(v) => pass{a}(x)(1)
  ; never{a}(x) => n
  }

--- The method is made where b is a type parameter of the definition
let hold{b}(y: b): holder(b) = new { add{_}{a}(x) => mk{a}{b}(x)(y) }

let len(xs: list)(acc: int): int =
  match xs with
  { nil => acc
  ; cons(x)(r) => len(r)(acc + 1)
  }

let first{a}{b}(p: pair(a)(b)): a = match p with { mk{_}{_}(x)(y) => x }
let second{a}{b}(p: pair(a)(b)): b = match p with { mk{_}{_}(x)(y) => y }

let read(x: cell): int = match x with { c(n) => n }
let same(n: int): int = n

--- Made when the program runs, so that nothing is known before
let upto(n: int)(acc: list): list =
  if(n == 0) then acc else upto(n - 1)(cons(n)(acc))

let main: int =
  let t = make(100) in
  --- at two types, and twice at one of them
  let a = keep{int}(t)(3) + len(keep{list}(t)(upto(4)(nil)))(0)
    + keep{int}(t)(5) in
  --- two parameters at the same type, and at two others
  let p = both{int}{int}(t)(7)(8) in
  let q = both{list}{int}(t)(upto(2)(nil))(9) in
  let b = first{int}{int}(p) * 10 + second{int}{int}(p)
    + len(first{list}{int}(q))(0) + second{list}{int}(q) in
  --- a linear type and an int
  let d = once{cell}(t)(c(2))(read) + once{int}(t)(3)(same) in
  --- beside a parameter that is an index, which stays one
  let s = sized{zero}{int}(t)(vnil)(4)
    + len(sized{succ(zero)}{list}(t)(vcons{zero}(1)(vnil))(upto(6)(nil)))(0)
    + tagged{int}{succ(zero)}(t)(2)(vcons{zero}(1)(vnil))
    + len(tagged{list}{zero}(t)(upto(3)(nil))(vnil))(0) in
  --- beside a type parameter of the type, which is at two types too
  let h = hold{int}(6) in
  let g = hold{list}(upto(3)(nil)) in
  let e = second{list}{int}(add{int}{list}(h)(upto(5)(nil)))
    + len(first{list}{int}(add{int}{list}(h)(upto(5)(nil))))(0)
    + first{int}{list}(add{list}{int}(g)(11)) in
  a + b * 3 + d * 5 + e * 7 + s * 11
    |};

  (* Test 282 *)
  run_reject_test
    ~name: "Reject: a method that calls itself at an ever larger type"
    ~code: "E0710" ~line: 10
    {|
data box: type -> type where
  { box: {a} a -> box(a)
  }

code grower: type where
  { grow: {a} grower -> a -> int -> int
  }

let make(u: unit): grower =
  new
  { grow{a}(x)(n) =>
      if(n == 0) then 0 else grow{box(a)}(make(()))(box{a}(x))(n - 1)
  }

let main: int = grow{int}(make(()))(1)(3)
    |};

  (* Test 283: Every method of a continuation and of an object is reached:
    the direct one at the closure's address, the others through the jumps
    before it *)
  run_test
    ~name: "Closures with several methods, each one invoked"
    ~expected: 607
    {|
data shape: type where
  { dot: shape
  ; line: int -> shape
  ; box: int -> int -> int -> shape
  ; ring: int -> int -> shape
  }

code meter: type where
  { low: meter -> int
  ; mid: meter -> int -> int -> int
  ; high: meter -> int
  }

--- A shape that is known only after n rounds
let pick(n: int)(k: int): shape =
  if(n == 0) then
    if(k % 4 == 0) then dot
    else if(k % 4 == 1) then line(k)
    else if(k % 4 == 2) then box(k)(k + 1)(k + 2)
    else ring(k)(k * 2)
  else pick(n - 1)(k + 1)

let gauge(n: int)(base: int): meter =
  if(n == 0) then
    new meter { low => base; mid(a)(b) => a * b + base; high => base * 2 }
  else gauge(n - 1)(base + 1)

let read(m: meter)(k: int): int =
  if(k % 3 == 0) then low(m)
  else if(k % 3 == 1) then mid(m)(k)(2)
  else high(m)

let sum(i: int)(m: meter)(acc: int): int =
  if(i == 0) then acc
  else
    let w = match pick(i % 3)(i) with
      { dot => 1
      ; line(a) => a
      ; box(a)(b)(c) => a + b + c
      ; ring(a)(b) => a * b
      } in
    sum(i - 1)(m)(acc + w + read(m)(i))

let main: int = sum(12)(gauge(2)(5))(0)
    |};

  (* Test 284 *)
  run_methods_test
    ~name: "The method that a closure's code begins with, and the jumps to the others";

  (* Test 285: The block of a frame that holds no data value is the block
    of the data that its method builds: a cell that is shared and dropped
    later, a linear value, the first block of a longer frame, and the
    cell that a destination gets *)
  run_test
    ~name: "A frame is the block of the value that its method builds"
    ~expected: 7610
    {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

data lin acc: type where
  { acc: int -> int -> acc
  }

data quad: type where
  { quad: int -> int -> int -> quad
  }

let bump(n: int): int =
  if(n == 0) then 1 else bump(n - 1) + 1

let upto(n: int)(tail: list): list =
  if(n == 0) then tail else upto(n - 1)(cons(n)(tail))

let sum(xs: list)(total: int): int =
  match xs with
  { nil => total
  ; cons(x)(rest) => sum(rest)(total + x)
  }

--- The frame that waits for the rest holds an int: it is the next cell
let incr(xs: list)(d: int): list =
  match xs with
  { nil => nil
  ; cons(x)(rest) => cons(x + d)(incr(rest)(d))
  }

let finish(s: acc)(n: int): int =
  if(n == 0) then
    match s with
    { acc(a)(b) => a * 100 + b
    }
  else finish(s)(n - 1)

--- The frame holds a, which goes into a linear value. After i rounds, so
--- that the call is the last thing a definition of its own does.
let first_kept(a: int)(n: int)(i: int): int =
  if(i == 0) then
    let r = bump(n) in
    finish(acc(a)(r))(n)
  else first_kept(a)(n)(i - 1)

let second_kept(a: int)(n: int)(i: int): int =
  if(i == 0) then
    let r = bump(n) in
    finish(acc(r)(a))(n)
  else second_kept(a)(n)(i - 1)

let weigh(q: quad)(n: int): int =
  if(n == 0) then
    match q with
    { quad(a)(b)(c) => a * 100 + b * 10 + c
    }
  else weigh(q)(n - 1)

--- A frame of more than one block
let spread(a: int)(b: int)(c: int)(e: int)(n: int)(i: int): int =
  if(i == 0) then
    let r = bump(n) in
    weigh(quad(a + r)(b)(c))(e)
  else spread(a)(b)(c)(e)(n)(i - 1)

let lose(q: quad)(n: int): int =
  if(n == 0) then 1 else lose(q)(n - 1)

--- The frame holds a, which goes into a value that is dropped: in one of
--- the three its field is the one it has in the frame
let lost_first(a: int)(n: int)(i: int): int =
  if(i == 0) then
    let r = bump(n) in
    lose(quad(a)(r)(r))(n)
  else lost_first(a)(n)(i - 1)

let lost_second(a: int)(n: int)(i: int): int =
  if(i == 0) then
    let r = bump(n) in
    lose(quad(r)(a)(r))(n)
  else lost_second(a)(n)(i - 1)

let lost_third(a: int)(n: int)(i: int): int =
  if(i == 0) then
    let r = bump(n) in
    lose(quad(r)(r)(a))(n)
  else lost_third(a)(n)(i - 1)

--- The frame holds a destination, and is the cell that it gets
let count_into(n: int)(ds: dest(list)): unit =
  if(n == 0) then fill(ds)(nil)
  else
    let y = bump(n) in
    let (d, ds2) = ds @ cons in
    let _ = fill(d)(y) in
    count_into(n - 1)(ds2)

let counted(n: int): list =
  let init = alloc{list}() in
  let r = update init with { (ds) => count_into(n)(ds) } in
  finalize(r)

--- A list from frames is used twice, and one is dropped but for its head
let rounds(n: int)(total: int): int =
  if(n == 0) then total
  else
    let ys = incr(upto(5)(nil))(n) in
    let zs = incr(upto(4)(nil))(n) in
    let head = match zs with
      { nil => 0
      ; cons(x)(rest) => x
      } in
    rounds(n - 1)(total + sum(ys)(0) + sum(ys)(0) + head)

let main: int =
  let a = rounds(3)(0) in
  let b = first_kept(7)(2)(1) + second_kept(5)(3)(1) in
  let c = spread(1)(2)(3)(2)(4)(1) in
  let d = sum(counted(6))(0) in
  let f = lost_first(8)(1)(1) + lost_second(8)(1)(1) + lost_third(8)(1)(1) in
  --- the dropped blocks are taken again
  let e = sum(upto(40)(nil))(0) in
  a + b * 3 + c * 5 + d * 7 + e + f
    |};

  (* Test 286 *)
  run_frame_test
    ~name: "The store that takes the block of a frame";

  (* Test 287: For Unsafe.own the lists of blocks go to the three words
    after the value and come back from there: the program goes on with
    them. In the abstract machine the value stays as it is. *)
  run_test
    ~name: "Unsafe: own"
    ~expected: 105555
    {|
data list: type where
  { nil: list
  ; cons: int -> list -> list
  }

let upto(n: int)(tail: list): list =
  if(n == 0) then tail else upto(n - 1)(cons(n)(tail))

let sum(xs: list)(acc: int): int =
  match xs with
  { nil => acc
  ; cons(x)(rest) => sum(rest)(acc + x)
  }

let main: int =
  let xs = upto(10)(nil) in
  let p = Unsafe.words(5) in
  let _ = Unsafe.put(p)(xs) in
  let _ = Unsafe.own(p) in
  let ys = Unsafe.take{list}(p) in
  let _ = Unsafe.release(p) in
  let zs = upto(4)(nil) in
  sum(zs)(0) * 10000 + sum(ys)(0) * 100 + sum(xs)(0)
    |};

  (* Test 288: A let! takes apart what it binds: a pair, and a value of a
    type with one constructor. An odd number ends the block before. *)
  run_test
    ~name: "Do block: let! with a pattern"
    ~expected: 4610207
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

data triple: type where
  { mk3: int -> int -> int -> triple
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

--- Half of an even number, and two more
let halves(n: int): option(tuple(int)(int)) =
  if(n % 2 == 0) then some(make(n / 2)(n / 2 + 2)) else none

let spread(n: int): option(triple) = some(mk3(n)(n * 2)(n * 3))

let run(n: int): option(int) =
  do Option {
    let! (x, y) = halves(n) in
    let! mk3(a)(b)(c) = spread(x + y) in
    let! make(u)(v) = halves(c) in
    return! (((x * 10 + y) * 100 + a) * 100 + b) * 10 + (v - u)
  }

let or_five(r: option(int)): int =
  match r with
  { none => 5
  ; some(v) => v
  }

let main: int = or_five(run(8)) + or_five(run(7))
    |};

  (* Test 289: The pattern of a pair has two names, as in a let *)
  run_reject_test
    ~name: "Reject: let! with a pattern of three names"
    ~code: "E0610" ~line: 23
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

let main: int =
  let r = do Option {
    let! (x, y, z) = some(make(1)(2)) in
    return! x + y
  } in
  match r with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 290: A let! with a pattern is a let! *)
  run_reject_test
    ~name: "Reject: let! with a pattern outside of a do block"
    ~code: "E0608" ~line: 12
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

let main: int =
  match (let! (x, y) = some(make(1)(2)) in some(x + y)) with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 291: let! x = f(&y) in u is let! (x, y) = f(y) in u, as for a
    let: with a type for x, and with &y as any of the arguments. The
    result is the first of the pair. *)
  run_test
    ~name: "Do block: & in a let!"
    ~expected: 2501
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

--- Twice a small number, and the number after it
let step(n: int): option(tuple(int)(int)) =
  if(n < 5) then some(make(n * 2)(n + 1)) else none

let scaled(k: int)(n: int): option(tuple(int)(int)) =
  some(make(k * n)(n + 10))

let run(start: int): option(int) =
  do Option {
    let counter = start in
    let! a = step(&counter) in
    let! b: int = step(&counter) in
    let! c = scaled(9)(&counter) in
    return! a * 1000 + b * 100 + c * 3 + counter
  }

let or_seven(r: option(int)): int =
  match r with
  { none => 7
  ; some(v) => v
  }

let main: int = or_seven(run(1)) + or_seven(run(4))
    |};

  (* Test 292: The result and what comes back are two names in a let! too *)
  run_reject_test
    ~name: "Reject: let! of a variable that the call takes with &"
    ~code: "E0605" ~line: 25
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

let step(n: int): option(tuple(int)(int)) = some(make(n * 2)(n + 1))

let run(n: int): option(int) =
  do Option {
    let! n = step(&n) in
    return! n
  }

let main: int =
  match run(1) with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 293: The type that is written is that of the result alone *)
  run_reject_test
    ~name: "Reject: let! with & and another type than the result has"
    ~code: "E0308" ~line: 25
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

module Option = struct
  let return{a}(x: a): option(a) = some(x)

  let bind{a}{b}(x: option(a))(f: a -> option(b)): option(b) =
    match x with
    { none => none
    ; some(v) => f(v)
    }
end

let step(n: int): option(tuple(int)(int)) = some(make(n * 2)(n + 1))

let run(n: int): option(int) =
  do Option {
    let! m: tuple(int)(int) = step(&n) in
    return! n
  }

let main: int =
  match run(1) with
  { none => 0
  ; some(v) => v
  }
    |};

  (* Test 294: (t, u) is a pair, by the constructor that let (x, y) takes
    apart: here the program's own. A pair as an argument, from either
    branch, in a pair, and in a constructor; (t) stays t. *)
  run_test
    ~name: "(t, u): a pair"
    ~expected: 2149561556
    {|
data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

let swap{a}{b}(xy: tuple(a)(b)): tuple(b)(a) =
  let (x, y) = xy in (y, x)

let ordered(m: int)(n: int): tuple(int)(int) =
  if(m < n) then (m, n) else (n, m)

let nested(n: int): tuple(tuple(int)(int))(int) = ((n, n + 1), n * (2 + 1))

let main: int =
  let (a, b) = swap((1, 2)) in
  let r = a * 10 + b in
  let (c, d) = ordered(9)(4) in
  let r = r * 100 + c * 10 + d in
  let (pq, y) = nested(5) in
  let (p, q) = pq in
  let r = (r * 100 + p * 10 + q) * 100 + y in
  match some((7, 8)) with
  { none => 0
  ; some(pair) => let (u, v) = pair in r * 100 + u * v
  }
    |};

  (* Test 295: A pair has two parts *)
  run_reject_test
    ~name: "Reject: (t, u, v)"
    ~code: "E0610" ~line: 7
    {|
data tuple: type -> type -> type where
  { make: {a}{b} a -> b -> tuple(a)(b)
  }

let main: int =
  let (a, b) = (1, 2, 3) in
  a + b
    |};

  (* Test 296: (t, u) needs the constructor of pairs *)
  run_reject_test
    ~name: "Reject: (t, u) without a constructor of pairs"
    ~code: "E0611" ~line: 3
    {|
let main: int =
  let p = (1, 2) in
  3
    |};

  (* Test 297 *)
  run_slots_test ~name: "A place beyond the registers is a word";

  (* Test 298: Twenty ints and a counter are more values than registers
    hold: the last ones are in words. They go around by one at a step,
    and at every third step they are turned over. *)
  run_test
    ~name: "More values than registers: ints that go around"
    ~expected: 6924
    {|
let spin(n: int)(a1: int)(a2: int)(a3: int)(a4: int)(a5: int)(a6: int)
    (a7: int)(a8: int)(a9: int)(a10: int)(a11: int)(a12: int)(a13: int)
    (a14: int)(a15: int)(a16: int)(a17: int)(a18: int)(a19: int)
    (a20: int): int =
  if(n == 0) then
    a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8
    + 9 * a9 + 10 * a10 + 11 * a11 + 12 * a12 + 13 * a13 + 14 * a14
    + 15 * a15 + 16 * a16 + 17 * a17 + 18 * a18 + 19 * a19 + 20 * a20
  else if(n % 3 == 0) then
    spin(n - 1)(a20)(a19)(a18)(a17)(a16)(a15)(a14)(a13)(a12)(a11)(a10)
      (a9)(a8)(a7)(a6)(a5)(a4)(a3)(a2)(a1)
  else
    spin(n - 1)(a2)(a3)(a4)(a5)(a6)(a7)(a8)(a9)(a10)(a11)(a12)(a13)(a14)
      (a15)(a16)(a17)(a18)(a19)(a20)(a1 + n)

let main: int =
  spin(25)(1)(2)(3)(4)(5)(6)(7)(8)(9)(10)(11)(12)(13)(14)(15)(16)(17)(18)
    (19)(20)
    |};

  (* Test 299: Thirteen lists, two places each. The first one grows and
    goes to the end; the sums at the end are taken while the other lists
    wait in the blocks of continuations. *)
  run_test
    ~name: "More values than registers: lists that go around"
    ~expected: 3984
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let sum(xs: list(int))(acc: int): int =
  match xs with
  { nil => acc
  ; cons(x)(rest) => sum(rest)(acc + x)
  }

let turn(n: int)(l1: list(int))(l2: list(int))(l3: list(int))
    (l4: list(int))(l5: list(int))(l6: list(int))(l7: list(int))
    (l8: list(int))(l9: list(int))(l10: list(int))(l11: list(int))
    (l12: list(int))(l13: list(int)): int =
  if(n == 0) then
    sum(l1)(0) + 2 * sum(l2)(0) + 3 * sum(l3)(0) + 4 * sum(l4)(0)
    + 5 * sum(l5)(0) + 6 * sum(l6)(0) + 7 * sum(l7)(0) + 8 * sum(l8)(0)
    + 9 * sum(l9)(0) + 10 * sum(l10)(0) + 11 * sum(l11)(0)
    + 12 * sum(l12)(0) + 13 * sum(l13)(0)
  else
    turn(n - 1)(l2)(l3)(l4)(l5)(l6)(l7)(l8)(l9)(l10)(l11)(l12)(l13)
      (cons(n)(l1))

let main: int =
  turn(30)(cons(1)(nil))(cons(2)(nil))(cons(3)(nil))(cons(4)(nil))
    (cons(5)(nil))(cons(6)(nil))(cons(7)(nil))(cons(8)(nil))(cons(9)(nil))
    (cons(10)(nil))(cons(11)(nil))(cons(12)(nil))(cons(13)(nil))
    |};

  (* Test 300: Fourteen floats: the last ones have no float register.
    The halves stay exact, so the sum times 1024 is a whole number. *)
  run_test
    ~name: "More values than registers: floats that go around"
    ~expected: 892292
    {|
let wave(n: int)(x1: float)(x2: float)(x3: float)(x4: float)(x5: float)
    (x6: float)(x7: float)(x8: float)(x9: float)(x10: float)(x11: float)
    (x12: float)(x13: float)(x14: float): float =
  if(n == 0) then
    x1 + 2.0 * x2 + 3.0 * x3 + 4.0 * x4 + 5.0 * x5 + 6.0 * x6 + 7.0 * x7
    + 8.0 * x8 + 9.0 * x9 + 10.0 * x10 + 11.0 * x11 + 12.0 * x12
    + 13.0 * x13 + 14.0 * x14
  else if(n % 4 == 0) then
    wave(n - 1)(x14)(x13)(x12)(x11)(x10)(x9)(x8)(x7)(x6)(x5)(x4)(x3)(x2)
      (x1)
  else
    wave(n - 1)(x2)(x3)(x4)(x5)(x6)(x7)(x8)(x9)(x10)(x11)(x12)(x13)(x14)
      (x1 * 0.5 + Unsafe.to_float(n))

let main: int =
  Unsafe.to_int(
    wave(30)(1.0)(2.0)(3.0)(4.0)(5.0)(6.0)(7.0)(8.0)(9.0)(10.0)(11.0)
      (12.0)(13.0)(14.0) * 1024.0)
    |};

  (* Test 301: A constructor with seventeen fields, built and matched,
    and a closure over seventeen values, called twice *)
  run_test
    ~name: "More values than registers: fields and captured values"
    ~expected: 11325
    {|
data wide: type where
  { wide: int -> int -> int -> int -> int -> int -> int -> int -> int
      -> int -> int -> int -> int -> int -> int -> int -> float -> wide
  }

let total(w: wide): int =
  match w with
  { wide(a1)(a2)(a3)(a4)(a5)(a6)(a7)(a8)(a9)(a10)(a11)(a12)(a13)(a14)
      (a15)(a16)(x) =>
      a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8
      + 9 * a9 + 10 * a10 + 11 * a11 + 12 * a12 + 13 * a13 + 14 * a14
      + 15 * a15 + 16 * a16 + Unsafe.to_int(x * 8.0)
  }

let build(k: int)(a1: int)(a2: int)(a3: int)(a4: int)(a5: int)(a6: int)
    (a7: int)(a8: int)(a9: int)(a10: int)(a11: int)(a12: int)(a13: int)
    (a14: int)(a15: int)(a16: int)(x: float): wide =
  wide(a16 + k)(a15)(a14)(a13)(a12)(a11)(a10)(a9)(a8)(a7)(a6)(a5)(a4)
    (a3)(a2)(a1)(x + 0.5)

let capture(a1: int)(a2: int)(a3: int)(a4: int)(a5: int)(a6: int)
    (a7: int)(a8: int)(a9: int)(a10: int)(a11: int)(a12: int)(a13: int)
    (a14: int)(a15: int)(a16: int)(x: float): int -> int =
  fun k =>
    k * (a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7
      + 8 * a8 + 9 * a9 + 10 * a10 + 11 * a11 + 12 * a12 + 13 * a13
      + 14 * a14 + 15 * a15 + 16 * a16)
    + Unsafe.to_int(x * 4.0)

let main: int =
  let f =
    capture(1)(2)(3)(4)(5)(6)(7)(8)(9)(10)(11)(12)(13)(14)(15)(16)(2.5) in
  total(build(3)(1)(2)(3)(4)(5)(6)(7)(8)(9)(10)(11)(12)(13)(14)(15)(16)
    (1.25))
  + f(2) + f(5)
    |};

  (* Test 302: Calls of C while sixteen values wait. The newest values
    are in words: arguments and results of the calls among them, ints
    and floats. *)
  run_test
    ~name: "More values than registers: calls of C"
    ~expected: 3929
    {|
let extern pow(x: float)(y: float): float = "pow"
let extern sqrt(x: float): float = "sqrt"

let calls(n: int)(a1: int)(a2: int)(a3: int)(a4: int)(a5: int)(a6: int)
    (a7: int)(a8: int)(a9: int)(a10: int)(a11: int)(a12: int)(a13: int)
    (x: float)(y: float): int =
  let p = Unsafe.words(3) in
  let _ = Unsafe.poke(p)(a13 + n) in
  let _ = Unsafe.poke(Unsafe.slot(p)(1))(a12) in
  let r = pow(x)(y) in
  let s = sqrt(r + x) in
  let q = Unsafe.peek(p) + Unsafe.peek(Unsafe.slot(p)(1)) in
  let _ = Unsafe.release(p) in
  let t =
    a1 + 2 * a2 + 3 * a3 + 4 * a4 + 5 * a5 + 6 * a6 + 7 * a7 + 8 * a8
    + 9 * a9 + 10 * a10 + 11 * a11 + 12 * a12 + 13 * a13 + q
    + Unsafe.to_int(s * 100.0) in
  if(n == 0) then t
  else
    calls(n - 1)(a2)(a3)(a4)(a5)(a6)(a7)(a8)(a9)(a10)(a11)(a12)(a13)
      (a1 + t % 7)(y)(x + 1.0)

let main: int =
  calls(4)(1)(2)(3)(4)(5)(6)(7)(8)(9)(10)(11)(12)(13)(2.0)(3.0)
    |};

  (* Test 303: An if on each of twelve parameters: what goes on after an
    if has them all, and the counter and the sum *)
  run_test
    ~name: "More values than registers: an if on each parameter"
    ~expected: 360448
    {|
let ifs(n: int)(acc: int)(a1: int)(a2: int)(a3: int)(a4: int)(a5: int)
    (a6: int)(a7: int)(a8: int)(a9: int)(a10: int)(a11: int)(a12: int)
    : int =
  let acc = if(a1 < n) then acc + a1 else acc * 2 in
  let acc = if(a2 < n) then acc + a2 else acc * 2 in
  let acc = if(a3 < n) then acc + a3 else acc * 2 in
  let acc = if(a4 < n) then acc + a4 else acc * 2 in
  let acc = if(a5 < n) then acc + a5 else acc * 2 in
  let acc = if(a6 < n) then acc + a6 else acc * 2 in
  let acc = if(a7 < n) then acc + a7 else acc * 2 in
  let acc = if(a8 < n) then acc + a8 else acc * 2 in
  let acc = if(a9 < n) then acc + a9 else acc * 2 in
  let acc = if(a10 < n) then acc + a10 else acc * 2 in
  let acc = if(a11 < n) then acc + a11 else acc * 2 in
  let acc = if(a12 < n) then acc + a12 else acc * 2 in
  if(n == 0) then acc
  else
    ifs(n - 1)(acc % 1000)(a2)(a3)(a4)(a5)(a6)(a7)(a8)(a9)(a10)(a11)(a12)
      (a1 + 1)

let main: int = ifs(9)(1)(1)(2)(3)(4)(5)(6)(7)(8)(9)(10)(11)(12)
    |};

  (* Test 304: t |> f is f(t). It takes its operands from the left and
    is below every other operator; a call on the right takes t as its
    last argument. *)
  run_test
    ~name: "t |> f: a call written the other way round"
    ~expected: 1461
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let inc(n: int): int = n + 1

let double(n: int): int = n * 2

let sub(a: int)(b: int): int = a - b

let id{a}(x: a): a = x

let flag(b: bool): int = if(b) then 1 else 0

let upto(n: int)(acc: list(int)): list(int) =
  if(n == 0) then acc else upto(n - 1)(cons(n)(acc))

let map(f: int -> int)(xs: list(int)): list(int) =
  match xs with
  { nil => nil
  ; cons(x)(rest) => cons(f(x))(map(f)(rest))
  }

let sum(acc: int)(xs: list(int)): int =
  match xs with
  { nil => acc
  ; cons(x)(rest) => sum(acc + x)(rest)
  }

let main: int =
  let a = 3 |> inc |> double in
  let b = 10 |> sub(3) in
  let c = 1 + 2 |> double in
  let d = 5 |> fun(x: int) => x * x in
  let e = 4 |> id{int} in
  let f = nil |> cons(7) |> cons(8) |> sum(0) in
  let g = upto(4)(nil) |> map(double) |> map(fun(x: int) => x + 1) |> sum(0) in
  let h = (2 |> inc) * (3 |> double) in
  let i = if(a < 9) then 1 |> inc else 0 in
  let j = 6 |> (if(b < 0) then inc else double) in
  let k = 1 < 2 && true |> flag in
  let p = 3 |> Unsafe.words in
  let _ = p |> Unsafe.release in
  a + 3 * b + 5 * c + 7 * d + 11 * e + 13 * f + 17 * g + 19 * h + 23 * i
  + 29 * j + 31 * k |> id{int}
    |};

  print_summary ()
