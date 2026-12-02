(**
  module: Common.Uses
  description: Usage modes for quantitative type system.
*)

type use = Era | Lin | Unr

module Use = struct

  let add m n =
    match m, n with
      Era, u | u, Era -> u
    | _ -> Unr

  let mul m n =
    match m, n with
      Era, _ | _, Era -> Era
    | Lin, u | u, Lin -> u
    | Unr, Unr -> Unr

  (* Usage across alternative branches: they must agree *)
  let join m n = if m = n then m else Unr

  let of_count n = if n = 0 then Era else if n = 1 then Lin else Unr

  (* Subusaging: a binding declared m may be used n times.
     Unr ≤ Lin and Unr ≤ Era; Lin and Era are incomparable. *)
  let leq m n = m = Unr || m = n

  let pp = function Era -> "0" | Lin -> "1" | Unr -> "ω"

end
