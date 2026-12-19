--- Tasks that run at the same time as what starts them. A task is a
--- thread of its own if the machine has a processor left for it; else it
--- runs at once, where it is started. Either way it is done after join.
--- A task has what its function holds: a linear value is moved to it, and
--- a destination is how its result comes back.
--- This module is unsafe inside: a task is what Unsafe.fork gives.
module Par: sig
  --- A task that was started. Linear: it is waited for, once.
  type lin task

  --- Starts f
  val fork(f: unit -o unit): task
  --- Waits until the task is done
  val join(t: task): unit

  --- Starts f; its value is there once the task is done:
  --- let x = Par.spawn(fun(u: unit) =o ..) in .. Par.get(x)
  val spawn{lin a}(f: unit -o a): lack(a)(task)
  --- Waits for the task, and gives the value
  val get{lin a}(x: lack(a)(task)): a
end = struct
  type task = int

  --- The function goes to two words, as the thread wants it, and gives
  --- them back as the first thing it does
  let fork(f: unit -o unit): task =
    let p = Unsafe.words(2) in
    let _ = Unsafe.put(p)(fun(q: int) =o
      let _ = Unsafe.release(q) in
      let _ = f() in
      0) in
    Unsafe.fork(p)

  let join(t: task): unit =
    let _ = Unsafe.join(t) in
    ()

  let spawn{lin a}(f: unit -o a): lack(a)(task) =
    update alloc{a}() with
    { (d) => fork(fun(u: unit) =o fill(d)(f(u))) }

  let get{lin a}(x: lack(a)(task)): a =
    finalize(update x with { (t) => join(t) })
end
