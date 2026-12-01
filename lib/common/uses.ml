(**
  module: Common.Uses
  description: Usage modes for quantitative type system.
*)

type use = Zero | Lin | Unr

module Use = struct

  let add m n =
    match m, n with
      Zero, u | u, Zero -> u
    | _ -> Unr

  let mul m n =
    match m, n with
      Zero, _ | _, Zero -> Zero
    | Lin, u | u, Lin -> u
    | Unr, Unr -> Unr

  (* Usage across alternative branches: they must agree *)
  let join m n = if m = n then m else Unr

  let of_count n = if n = 0 then Zero else if n = 1 then Lin else Unr

  (* Subusaging: a binding declared m may be used n times.
     Unr ≤ Lin and Unr ≤ Zero; Lin and Zero are incomparable. *)
  let leq m n = m = Unr || m = n

  let pp = function Zero -> "0" | Lin -> "1" | Unr -> "ω"

end
