open Stdlib

--- Prints a greeting. The result of main, which the program prints at its
--- end, is the number of bytes of the greeting.
let main(): int =
  let greeting = "Hello, world!\n" in
  let n = Str.length(&greeting) in
  let _ = Io.print(greeting) in
  n
