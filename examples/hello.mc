open Stdlib
open Tuple

--- Prints a greeting. The result of main, which the program prints at its
--- end, is the number of bytes of the greeting.
let main: int =
  let greeting = "Hello, world!\n" in
  match Str.length(greeting) with
  { mk_tuple(n)(greeting) =>
      let _ = Io.print(greeting) in
      n
  }
