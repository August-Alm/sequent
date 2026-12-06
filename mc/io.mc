--- Input and output: the standard output, and files.
--- A file is linear: every operation gives it back, and close ends it.
--- The program aborts with code 3 if a file or an output does not take
--- what is written or does not give what is read, and with code 4 if a
--- file that is to be written cannot be opened.
--- This module is unsafe: it reads a string and a view the way Str lays
--- them out, which nothing here says.
module Io: sig
  type lin file

  --- To the standard output; the string is gone then
  let print(s: Str.t): unit
  --- To the standard output
  let show(v: Str.view): unit

  --- A new file of that name, or the emptied one that was there
  let create(name: Str.t): file
  --- The file of that name, to be written at its end
  let append(name: Str.t): file
  --- The file of that name, to be read, if there is one
  let existing(name: Str.t): Option.option(file)
  --- The string is gone then
  let write(f: file)(s: Str.t): file
  --- The string comes back: let f = Io.send(f)(&s) in
  let send(f: file)(s: Str.t): Tuple.tuple(file)(Str.t)
  --- All that is left to read: let s = Io.read(&f) in
  let read(f: file): Tuple.tuple(Str.t)(file)
  let close(f: file): unit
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

  --- A view is the address of two words: the address of its first byte,
  --- and the number of bytes
  let show(v: Str.view): unit =
    let d = Unsafe.cast{int}(v) in
    write_all(Unsafe.peek(d))(Unsafe.peek(d + 8))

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

  let existing(name: Str.t): Option.option(file) =
    let f = open_as(name)(114) in
    if(f == 0) then Option.none{file} else Option.some{file}(f)

  let send(f: file)(s: Str.t): Tuple.tuple(file)(Str.t) =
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
  let read(f: file): Tuple.tuple(Str.t)(file) =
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
end
