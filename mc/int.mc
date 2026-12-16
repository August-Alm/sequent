--- Ints: the 64-bit numbers of the machine. Needs Option, Tuple and Str.
module Int = struct
  type t = int

  let less(x: int)(y: int): bool = x < y

  let unread(s: Str.t): Tuple.tuple(Option.option(int))(Str.t) =
    Tuple.mk_tuple{Option.option(int)}{Str.t}(Option.none{int})(s)

  --- The bytes from i up to n. The digits so far make the number 0 - m:
  --- below zero an int has room for one number more.
  let digits(s: Str.t)(i: int)(n: int)(negative: bool)
      (m: int): Tuple.tuple(Option.option(int))(Str.t) =
    if(i == n) then
      let x = if(negative) then m else 0 - m in
      if(not(negative) && x < 0) then unread(s)
      else Tuple.mk_tuple{Option.option(int)}{Str.t}(Option.some{int}(x))(s)
    else
      let c = Str.get(&s)(i) in
      let lowest = 0 - 922337203685477580 in
      if(c < 48 || 57 < c) then unread(s)
      else if(m < lowest || (m == lowest && 56 < c)) then unread(s)
      else digits(s)(i + 1)(n)(negative)(m * 10 - (c - 48))

  --- The int that all of s is: digits, after a - or not, as 12 or -7.
  --- None also for a number that an int has no room for.
  let parse(s: Str.t): Tuple.tuple(Option.option(int))(Str.t) =
    let n = Str.length(&s) in
    if(n == 0) then unread(s)
    else
      let c = Str.get(&s)(0) in
      let first = if(c == 45) then 1 else 0 in
      if(first == n) then unread(s) else digits(s)(first)(n)(c == 45)(0)

  --- The number of digits of m, which is zero or below, added to k
  let width(m: int)(k: int): int =
    if(0 - 10 < m) then k + 1 else width(m / 10)(k + 1)

  --- The digits of m, which is zero or below, are written up to byte i
  let write(s: Str.t)(i: int)(m: int): Str.t =
    let q = m / 10 in
    let s = Str.set(s)(i - 1)(48 + (q * 10 - m)) in
    if(q == 0) then s else write(s)(i - 1)(q)

  --- The string that parse reads as n: its digits, after a - below zero
  let to_str(n: int): Str.t =
    let m = if(n < 0) then n else 0 - n in
    let k = width(m)(if(n < 0) then 1 else 0) in
    write(Str.make(k)(45))(k)(m)
end
