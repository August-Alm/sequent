--- Input and output. So far there is the standard output.
module Io = struct
  --- Prints the string, which is gone then
  let print(s: Str.t): unit = Str.free(Str.print(s))
end
