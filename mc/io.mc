--- Input and output: the standard output, files, and the arguments that
--- the program is run with.
--- A file is linear: every operation gives it back, and close ends it.
--- The program aborts with code 3 if a file or an output does not take
--- what is written or does not give what is read, with code 4 if a file
--- that is to be written cannot be opened, with code 1 at an argument
--- that is not there, and with code 5 at one that is no int.
--- This module is unsafe: it reads a string the way Str lays it out,
--- which nothing here says. Needs Option, Tuple, Stream, Str and Int.
module Io: sig
  type lin file

  --- The number of arguments, with the name of the program, which is
  --- argument 0
  val argc(): int
  --- For 0 <= i < argc(): the argument, as a new string
  val argv_str(i: int): Str.t
  --- The argument as an int: all of it has to be one, as for Int.parse
  val argv_int(i: int): int

  --- To the standard output; the string is gone then
  val print(s: Str.t): unit

  --- A new file of that name, or the emptied one that was there
  val create(name: Str.t): file
  --- The file of that name, to be written at its end
  val append(name: Str.t): file
  --- The file of that name, to be read, if there is one
  val existing(name: Str.t): Option.t(file)
  --- The string is gone then
  val write(f: file)(s: Str.t): file
  --- The string comes back: let f = Io.send(f)(&s) in
  val send(f: file)(s: Str.t): Tuple.t(file)(Str.t)
  --- All that is left to read: let s = Io.read(&f) in
  val read(f: file): Tuple.t(Str.t)(file)
  val close(f: file): unit

  --- The lines of the file of that name, each without the byte 10 that
  --- ends it; none if there is no such file or nothing in it. The file
  --- is read at once, and a line is made when it is read.
  val lines(name: Str.t): Option.t(Stream.t(Str.t))
end = struct
  --- The address of a FILE of C
  type file = int

  let extern write_to(fd: int)(p: int)(n: int): int = "write"
  let extern fopen(name: int)(mode: int): int = "fopen"
  let extern fwrite(p: int)(size: int)(n: int)(f: int): int = "fwrite"
  let extern fread(p: int)(size: int)(n: int)(f: int): int = "fread"
  let extern ftell(f: int): int = "ftell"
  let extern fseek(f: int)(offset: int)(from: int): int = "fseek"
  let extern fclose(f: int): int = "fclose"
  let extern memmove(to: int)(from: int)(bytes: int): int = "memmove"
  let extern arguments(): int = "seq_argc"
  --- The number of bytes of argument i, or -1 if there is none
  let extern argument_size(i: int): int = "seq_argv_size"
  let extern argument_copy(i: int)(to: int): int = "seq_argv_copy"

  let argc(): int = arguments()

  let argv_str(i: int): Str.t =
    let n = argument_size(i) in
    if(n < 0) then Unsafe.abort(1)
    else
      let a = Unsafe.cast{int}(Str.make(n)(0)) in
      let _ = argument_copy(i)(a + 8) in
      Unsafe.cast{Str.t}(a)

  let argv_int(i: int): int =
    let s = argv_str(i) in
    let x = Int.parse(&s) in
    let _ = Str.free(s) in
    match x with
    { Option.none => Unsafe.abort(5)
    ; Option.some(n) => n
    }

  --- The output may take a part only: then the rest is written again
  let write_all(p: int)(n: int): unit =
    if(n == 0) then ()
    else
      let k = write_to(1)(p)(n) in
      if(0 < k) then write_all(p + k)(n - k) else Unsafe.abort(3)

  --- A string is the address of a word with the number of bytes, which
  --- follow it and end with a 0 byte
  let print(s: Str.t): unit =
    let a = Unsafe.cast{int}(s) in
    let _ = write_all(a + 8)(Unsafe.peek(a)) in
    Str.free(Unsafe.cast{Str.t}(a))

  --- Opened as fopen of C does with the mode of that letter: 0 if it
  --- cannot be
  let open_as(name: Str.t)(letter: int): int =
    let a = Unsafe.cast{int}(name) in
    let mode = Unsafe.words(1) in
    let _ = Unsafe.poke8(mode)(letter) in
    let f = fopen(a + 8)(mode) in
    let _ = Unsafe.release(mode) in
    let _ = Str.free(Unsafe.cast{Str.t}(a)) in
    f

  let opened(f: int): file = if(f == 0) then Unsafe.abort(4) else f

  let create(name: Str.t): file = opened(open_as(name)(119))

  let append(name: Str.t): file = opened(open_as(name)(97))

  let existing(name: Str.t): Option.t(file) =
    let f = open_as(name)(114) in
    if(f == 0) then Option.none{file} else Option.some{file}(f)

  let send(f: file)(s: Str.t): Tuple.t(file)(Str.t) =
    let a = Unsafe.cast{int}(s) in
    let n = Unsafe.peek(a) in
    if(fwrite(a + 8)(1)(n)(f) == n) then
      Tuple.mk_tuple{file}{Str.t}(f)(Unsafe.cast{Str.t}(a))
    else Unsafe.abort(3)

  let write(f: file)(s: Str.t): file =
    let (f, s) = send(f)(s) in
    let _ = Str.free(s) in
    f

  --- The number of bytes is that from here to the end, which a file that
  --- is no file on a disk does not tell
  let read(f: file): Tuple.t(Str.t)(file) =
    let here = ftell(f) in
    if(here < 0) then Unsafe.abort(3)
    else
      let _ = fseek(f)(0)(2) in
      let n = ftell(f) - here in
      let _ = fseek(f)(here)(0) in
      let a = Unsafe.cast{int}(Str.make(n)(0)) in
      if(fread(a + 8)(1)(n)(f) == n) then
        Tuple.mk_tuple{Str.t}{file}(Unsafe.cast{Str.t}(a))(f)
      else Unsafe.abort(3)

  let close(f: file): unit =
    if(fclose(f) == 0) then () else Unsafe.abort(3)

  --- The number of bytes from byte i of the text to a byte 10 or the
  --- end, counted from n on
  let line_size(text: int)(i: int)(n: int): int =
    if(i + n == Unsafe.peek(text)) then n
    else if(Unsafe.peek8(text + 8 + i + n) == 10) then n
    else line_size(text)(i)(n + 1)

  --- The line that begins at byte i, and where the next one begins, if
  --- there is one. The text is released with its last line.
  let line_at(text: int)(i: int): Tuple.t(Str.t)(Option.t(int)) =
    let n = line_size(text)(i)(0) in
    let line = Unsafe.cast{int}(Str.make(n)(0)) in
    let _ = memmove(line + 8)(text + 8 + i)(n) in
    let next =
      if(i + n + 1 < Unsafe.peek(text)) then Option.some{int}(i + n + 1)
      else
        let _ = Unsafe.release(text) in
        Option.none{int} in
    Tuple.mk_tuple{Str.t}{Option.t(int)}(Unsafe.cast{Str.t}(line))(next)

  let lines(name: Str.t): Option.t(Stream.t(Str.t)) =
    match existing(name) with
    { Option.none => Option.none{Stream.t(Str.t)}
    ; Option.some(f) =>
        let (s, f) = read(f) in
        let _ = close(f) in
        let text = Unsafe.cast{int}(s) in
        if(Unsafe.peek(text) == 0) then
          let _ = Unsafe.release(text) in
          Option.none{Stream.t(Str.t)}
        else
          Option.some{Stream.t(Str.t)}(Stream.unfold{Str.t}{int}
            (fun(i: int) => line_at(text)(i))(0))
    }
end
