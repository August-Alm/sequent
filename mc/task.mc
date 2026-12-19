--- Tasks that run at the same time as what starts them. A task is a
--- thread of its own if the machine has a processor left for it; else it
--- runs at once, where it is started. Either way it is done after join.
--- A task has what its function holds: a linear value is moved to it, and
--- a destination is how its result comes back. What is not linear and
--- used elsewhere too is copied for the task, all of it: starting a task
--- takes time for everything that its function holds. A large value that
--- tasks only read is better an array that is lent.
--- This module is unsafe inside: a task is what Unsafe.fork gives.
module Task: sig
  --- A task that was started. Linear: it is waited for, once.
  type lin t
  --- A value that a task makes. Linear, and only get takes it: so it is
  --- not read before the task is done.
  type lin future: type -> type

  --- Starts f
  val fork(f: unit -o unit): t
  --- Waits until the task is done
  val join(task: t): unit

  --- Starts f; its value is there once the task is done:
  --- let x = Task.spawn(fun(u: unit) =o ..) in .. Task.get(x)
  val spawn{lin a}(f: unit -o a): future(a)
  --- Waits for the task, and gives the value
  val get{lin a}(x: future(a)): a
end = struct
  type t = int
  --- The value with the task beside it, until the task has filled it
  type future(a: type) = lack(a)(t)

  --- The function goes to two words, as the thread wants it, and gives
  --- them back as the first thing it does
  let fork(f: unit -o unit): t =
    let p = Unsafe.words(2) in
    let _ = Unsafe.put(p)(fun(q: int) =o
      let _ = Unsafe.release(q) in
      let _ = f() in
      0) in
    Unsafe.fork(p)

  let join(task: t): unit =
    let _ = Unsafe.join(task) in
    ()

  let spawn{lin a}(f: unit -o a): future(a) =
    update alloc{a}() with
    { (d) => fork(fun(u: unit) =o fill(d)(f(u))) }

  let get{lin a}(x: future(a)): a =
    finalize(update x with { (task) => join(task) })
end
