--- Computations that run in parallel, as in Haskell's Par monad. A
--- computation is run by Par.run; it can start others with fork, and
--- they pass values through cells: a promise is where a value is put,
--- once, and a future is where it is taken from, once. A computation that
--- gets a value which is not there yet waits without holding a thread;
--- the threads of the program, as many as it has processors, run whatever
--- can go on. With return and bind, do Par { .. } is a computation.
--- A computation owns what it holds: a value that goes to another one, by
--- fork or by put, is copied where it is used elsewhere too.
--- This module is unsafe inside. Needs Tuple, List, Stream and Array.
module Par: sig
  type lin t: type -> type
  --- Where a value is put
  type lin promise: type -> type
  --- Where that value is taken from
  type lin future: type -> type

  val return{lin a}(x: a): t(a)
  val bind{lin a}{lin b}(m: t(a))(f: a -o t(b)): t(b)

  --- What m gives, once m and all that it started are done
  val run{lin a}(m: t(a)): a
  --- Starts m, and goes on
  val fork(m: t(unit)): t(unit)

  --- A cell without a value:
  --- let! (p, f) = Par.cell() in ..
  val cell{lin a}(): t(Tuple.t(promise(a))(future(a)))
  val put{lin a}(p: promise(a))(x: a): t(unit)
  --- Waits until the value is put
  val get{lin a}(f: future(a)): t(a)

  --- Starts m; its value is there once it is done:
  --- let! f = Par.spawn(m) in .. let! x = Par.get(f) in ..
  val spawn{lin a}(m: t(a)): t(future(a))

  --- f of each element, each in a computation of its own. The results
  --- are in the order of the elements.
  val fanout_list{lin a}{lin b}(f: a -> b)(xs: List.t(a)): t(List.t(b))
  --- The same for a stream, which is read to its end before the first
  --- result is there
  val fanout_stream{lin a}{lin b}(f: a -> b)(s: Stream.t(a))
    : t(Stream.t(b))
  --- The same for an array, which comes back:
  --- let! bs = Par.fanout_array(f)(&arr) in ..
  val fanout_array{a}{b}(f: a -> b)(arr: Array.t(a))
    : t(Tuple.t(Array.t(b))(Array.t(a)))
end = struct
  --- A computation takes what goes on with its value
  type t(a: type) = (a -o unit) -o unit

  --- The address of a cell of nine words: whether the value is there or a
  --- job waits for it (0, 1, 2: see the driver), a word of the driver,
  --- two for what goes on with the value, two for the value, and three
  --- for Unsafe.own
  type promise(a: type) = int
  type future(a: type) = int

  --- The driver runs functions of type int -o int as jobs: each is at the
  --- address of two words, which it gets as its argument
  let extern run_jobs(first: int)(result: int): int = "seq_par_run"
  let extern queue(job: int): int = "seq_par_fork"
  let extern full(cell: int): int = "seq_par_full"
  let extern wait(cell: int): int = "seq_par_wait"
  let extern wake(cell: int): int = "seq_par_put"

  let return{lin a}(x: a): t(a) = fun(k: a -o unit) =o k(x)

  let bind{lin a}{lin b}(m: t(a))(f: a -o t(b)): t(b) =
    fun(k: b -o unit) =o m(fun(x: a) =o f(x)(k))

  --- The value goes to three words, with a 1 in the third. The five
  --- after them are for Unsafe.own, of no value: so the driver gets at
  --- the lists of blocks here, where the blocks of values end up.
  let run{lin a}(m: t(a)): a =
    let r = Unsafe.words(8) in
    let p = Unsafe.words(2) in
    let _ = Unsafe.put(p)(fun(q: int) =o
      let _ = Unsafe.release(q) in
      let _ = m(fun(x: a) =o
        let _ = Unsafe.put(r)(x) in
        let _ = Unsafe.poke(r + 16)(1) in
        ()) in
      0) in
    let _ = run_jobs(p)(r) in
    let _ = Unsafe.own(r + 24) in
    let x = Unsafe.take{a}(r) in
    let _ = Unsafe.release(r) in
    x

  let fork(m: t(unit)): t(unit) =
    fun(k: unit -o unit) =o
      let p = Unsafe.words(5) in
      let _ = Unsafe.put(p)(fun(q: int) =o
        let _ = Unsafe.release(q) in
        let _ = m(fun(u: unit) =o ()) in
        0) in
      let _ = Unsafe.own(p) in
      let _ = queue(p) in
      k()

  let cell{lin a}(): t(Tuple.t(promise(a))(future(a))) =
    fun(k: Tuple.t(promise(a))(future(a)) -o unit) =o
      let c = Unsafe.words(9) in
      k(Tuple.mk_tuple{promise(a)}{future(a)}(c)(c))

  let put{lin a}(p: promise(a))(x: a): t(unit) =
    fun(k: unit -o unit) =o
      let _ = Unsafe.put(p + 32)(x) in
      let _ = Unsafe.own(p + 32) in
      let _ = wake(p) in
      k()

  --- The value of the cell, which is given back
  let taken{lin a}(c: int): a =
    let x = Unsafe.take{a}(c + 32) in
    let _ = Unsafe.release(c) in
    x

  --- Waits until the value is put, which stays in the cell. If it is not
  --- there, what goes on goes to the cell, and the job ends. If the
  --- value has come meanwhile, it goes on here.
  let ready(c: int): t(unit) =
    fun(k: unit -o unit) =o
      if(full(c) == 1) then k()
      else
        let _ = Unsafe.put(c + 16)(fun(c': int) =o
          let _ = k() in
          0) in
        if(wait(c) == 1) then ()
        else
          let go = Unsafe.take{int -o int}(c + 16) in
          let _ = go(c) in
          ()

  let get{lin a}(f: future(a)): t(a) =
    fun(k: a -o unit) =o ready(f)(fun(u: unit) =o k(taken{a}(f)))

  --- The cell where a computation that is started here puts the value
  --- of m
  let start{lin a}(m: t(a)): int =
    let c = Unsafe.words(9) in
    let child =
      fun(after: unit -o unit) =o m(fun(x: a) =o put{a}(c)(x)(after)) in
    let _ = fork(child)(fun(u: unit) =o ()) in
    c

  let spawn{lin a}(m: t(a)): t(future(a)) =
    fun(k: future(a) -o unit) =o k(start{a}(m))

  --- The computation of f(x): f runs when the computation does
  let apply{lin a}{lin b}(f: a -> b)(x: a): t(b) =
    fun(k: b -o unit) =o k(f(x))

  --- All are started before the first value is waited for
  let fanout_list{lin a}{lin b}(f: a -> b)(xs: List.t(a)): t(List.t(b)) =
    fun(k: List.t(b) -o unit) =o
      match xs with
      { List.nil => k(List.nil{b})
      ; List.cons(x)(rest) =>
          let c = start{b}(apply{a}{b}(f)(x)) in
          fanout_list{a}{b}(f)(rest)(fun(ys: List.t(b)) =o
            get{b}(c)(fun(y: b) =o k(List.cons{b}(y)(ys))))
      }

  let fanout_stream{lin a}{lin b}(f: a -> b)(s: Stream.t(a))
      : t(Stream.t(b)) =
    fun(k: Stream.t(b) -o unit) =o
      let (x, rest) = Stream.read{a}(s) in
      let c = start{b}(apply{a}{b}(f)(x)) in
      match rest with
      { Option.none =>
          get{b}(c)(fun(y: b) =o k(Stream.single{b}(y)))
      ; Option.some(s') =>
          fanout_stream{a}{b}(f)(s')(fun(ys: Stream.t(b)) =o
            get{b}(c)(fun(y: b) =o k(Stream.cons{b}(y)(ys))))
      }

  --- Goes on with the cells once the values of those from i on are there
  let all_ready(cells: Array.t(int))(i: int)(k: Array.t(int) -o unit)
      : unit =
    let (n, cells) = Array.length{int}(cells) in
    if(i == n) then k(cells)
    else
      let (c, cells) = Array.get{int}(cells)(i) in
      ready(c)(fun(u: unit) =o all_ready(cells)(i + 1)(k))

  --- An array of the cells first, and then each cell gives way to its
  --- value
  let fanout_array{a}{b}(f: a -> b)(arr: Array.t(a))
      : t(Tuple.t(Array.t(b))(Array.t(a))) =
    fun(k: Tuple.t(Array.t(b))(Array.t(a)) -o unit) =o
      let (cells, arr) =
        Array.map{a}{int}(fun(x: a) => start{b}(apply{a}{b}(f)(x)))(arr) in
      all_ready(cells)(0)(fun(cells: Array.t(int)) =o
        let bs = Array.map_free{int}{b}(fun(c: int) => taken{b}(c))(cells) in
        k(Tuple.mk_tuple{Array.t(b)}{Array.t(a)}(bs)(arr)))
end
