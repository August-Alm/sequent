--- Floats: the 64-bit numbers of C. The operators + - * / == < take two
--- floats as they take two ints, and nothing turns an int into a float by
--- itself: 1.5 + Float.of_int(1). With a NaN, == and < are false.
--- Needs Option, Tuple and Str.
module Float = struct
  type t = float

  let less(x: float)(y: float): bool = x < y

  let of_int(n: int): float = Unsafe.to_float(n)
  --- Without the fraction: 2 for 2.75, and -2 for 0.0 - 2.75
  let to_int(x: float): int = Unsafe.to_int(x)

  --- The functions of the C library
  let extern sqrt(x: float): float = "sqrt"
  let extern pow(x: float)(y: float): float = "pow"
  let extern exp(x: float): float = "exp"
  let extern log(x: float): float = "log"
  let extern sin(x: float): float = "sin"
  let extern cos(x: float): float = "cos"

  let unread(s: Str.t): Tuple.tuple(Option.option(float))(Str.t) =
    Tuple.mk_tuple{Option.option(float)}{Str.t}(Option.none{float})(s)

  --- The bytes from i up to n. So far count digits make the number m, and
  --- scale is 0.0 before the marker, then 1.0 times 10.0 for each digit.
  let digits(s: Str.t)(i: int)(n: int)(sign: float)(m: float)(scale: float)
      (count: int): Tuple.tuple(Option.option(float))(Str.t) =
    if(i == n) then
      if(count == 0) then unread(s)
      else
        let x = sign * m / (if(scale == 0.0) then 1.0 else scale) in
        Tuple.mk_tuple{Option.option(float)}{Str.t}(Option.some{float}(x))(s)
    else
      let c = Str.get(&s)(i) in
      if(47 < c && c < 58) then
        digits(s)(i + 1)(n)(sign)(m * 10.0 + of_int(c - 48))(scale * 10.0)
          (count + 1)
      else if(scale == 0.0 && (c == 46 || c == 44)) then
        digits(s)(i + 1)(n)(sign)(m)(1.0)(count)
      else unread(s)

  --- The float that all of s is: digits with at most one . or , among
  --- them, after a - or not, as 12 or -0,5 or .25. The float nearest to
  --- what is written, if that has no more than 15 digits.
  let parse(s: Str.t): Tuple.tuple(Option.option(float))(Str.t) =
    let n = Str.length(&s) in
    if(n == 0) then unread(s)
    else
      let c = Str.get(&s)(0) in
      if(c == 45) then digits(s)(1)(n)(0.0 - 1.0)(0.0)(0.0)(0)
      else digits(s)(0)(n)(1.0)(0.0)(0.0)(0)
end
