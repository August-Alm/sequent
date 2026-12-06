--- Floats: the 64-bit numbers of C. The operators + - * / == < take two
--- floats as they take two ints, and nothing turns an int into a float by
--- itself: 1.5 + Float.of_int(1). With a NaN, == and < are false.
module Float = struct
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
end
