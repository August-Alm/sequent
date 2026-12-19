(**
  module: Common.External
  description: External types and values used across all IRs.
*)

open Stdint

(* External types are always positive *)
type ext_type =
    Int
  (* Only down to Melcore: Core and below know its values as the ints 1 and 0 *)
  | Bool
  | Float

type ext_value =
    IntVal of int64
  | BoolVal of bool
  | FloatVal of float

let type_of = function
    IntVal _ -> Int
  | BoolVal _ -> Bool
  | FloatVal _ -> Float

(** The type that Core and below have for a type *)
let word_type = function
    Bool -> Int
  | (Int | Float) as t -> t

(** The machine word of a value: true is 1, false is 0, a float is its bits *)
let word_of_value = function
    IntVal n -> n
  | BoolVal b -> if b then 1L else 0L
  | FloatVal x -> Stdlib.Int64.bits_of_float x

(** Convert ext_type to string *)
let ext_type_to_string = function
    Int -> "int"
  | Bool -> "bool"
  | Float -> "float"

(** Convert ext_value to string *)
let ext_value_to_string = function
  | IntVal x -> Int64.to_string x
  | BoolVal b -> string_of_bool b
  (* With a dot, as it is written *)
  | FloatVal x ->
      let s = Printf.sprintf "%.17g" x in
      if String.for_all (fun c -> c = '-' || (c >= '0' && c <= '9')) s
      then s ^ ".0" else s

(* A function of C: its name there, and the type of what it returns *)
type c_function = { symbol: string; result: ext_type }

(* ========================================================================= *)
(* Builtin operators on external values                                      *)
(* ========================================================================= *)

type binop =
    Add | Sub | Mul | Div | Rem  (* t + u, t - u, t * u, t / u, t % u *)
  | Eq | Lt                      (* t == u, t < u *)
  | And | Or                     (* t && u, t || u; both operands are evaluated *)
  (* Unsafe.poke(p)(v): the word v goes to address p *)
  | Poke
  (* Unsafe.poke8(p)(v): the low byte of v goes to address p *)
  | Poke8
  (* Unsafe.slot(a)(i): the address of word i after the first word of a *)
  | Slot
  (* t + u, t - u, t * u, t / u, t == u, t < u on floats *)
  | FAdd | FSub | FMul | FDiv | FEq | FLt

type unop =
    Not                          (* not(t) *)
  | Words                        (* Unsafe.words(n): the address of n new words, all 0 *)
  | Release                      (* Unsafe.release(p): gives the words at p back *)
  | Peek                         (* Unsafe.peek(p): the word at address p *)
  | Peek8                        (* Unsafe.peek8(p): the byte at address p, 0 to 255 *)
  | Abort                        (* Unsafe.abort(n): the program ends with status n *)
  | ToFloat                      (* Unsafe.to_float(n): the int as a float *)
  | ToInt                        (* Unsafe.to_int(x): the float without its fraction *)
  | OfBits                       (* Unsafe.float_of_bits(n): the float with the bits of n *)
  | Bits                         (* Unsafe.bits_of_float(x): the bits of the float *)
  (* Unsafe.fork(p): a thread runs the function of type int -o int that
    Unsafe.put put at address p, on p. Gives what stands for the thread.
    Of what the function holds, the thread gets a copy where there are
    other names of it. *)
  | Fork
  (* Unsafe.join(t): waits for the thread, once; the result of its function *)
  | Join

(** The operator on floats that is written as an operator on ints *)
let float_operator = function
    Add -> Some FAdd | Sub -> Some FSub | Mul -> Some FMul | Div -> Some FDiv
  | Eq -> Some FEq | Lt -> Some FLt
  | _ -> None

(** The types of the two operands and of the result *)
let binop_type = function
    Add | Sub | Mul | Div | Rem -> (Int, Int, Int)
  | Eq | Lt -> (Int, Int, Bool)
  | And | Or -> (Bool, Bool, Bool)
  | Poke | Poke8 | Slot -> (Int, Int, Int)
  | FAdd | FSub | FMul | FDiv -> (Float, Float, Float)
  | FEq | FLt -> (Float, Float, Bool)

(** The type of the operand and of the result *)
let unop_type = function
    Not -> (Bool, Bool)
  | Words | Release | Peek | Peek8 | Abort | Fork | Join -> (Int, Int)
  | ToFloat | OfBits -> (Int, Float)
  | ToInt | Bits -> (Float, Int)

(** The types of an operator in Core and below *)
let binop_words (op: binop) : ext_type * ext_type * ext_type =
  let (left, right, result) = binop_type op in
  (word_type left, word_type right, word_type result)

let unop_words (op: unop) : ext_type * ext_type =
  let (operand, result) = unop_type op in
  (word_type operand, word_type result)

let binop_to_string = function
    Add | FAdd -> "+" | Sub | FSub -> "-" | Mul | FMul -> "*" | Div | FDiv -> "/"
  | Rem -> "%" | Eq | FEq -> "==" | Lt | FLt -> "<" | And -> "&&" | Or -> "||"
  | Poke -> "Unsafe.poke" | Poke8 -> "Unsafe.poke8" | Slot -> "Unsafe.slot"

let unop_to_string = function
    Not -> "not"
  | Words -> "Unsafe.words" | Release -> "Unsafe.release" | Peek -> "Unsafe.peek"
  | Peek8 -> "Unsafe.peek8"
  | Abort -> "Unsafe.abort"
  | ToFloat -> "Unsafe.to_float" | ToInt -> "Unsafe.to_int"
  | OfBits -> "Unsafe.float_of_bits" | Bits -> "Unsafe.bits_of_float"
  | Fork -> "Unsafe.fork" | Join -> "Unsafe.join"

(** What an operator computes, on machine words. The operators on memory
    compute nothing: only a machine with a memory can run them. *)
let eval_binop (op: binop) (m: int64) (n: int64) : int64 =
  let word b = if b then 1L else 0L in
  let float = Stdlib.Int64.float_of_bits in
  let bits = Stdlib.Int64.bits_of_float in
  match op with
    Add -> Int64.add m n
  | Sub -> Int64.sub m n
  | Mul -> Int64.mul m n
  | Div -> Int64.div m n
  | Rem -> Int64.rem m n
  | Eq -> word (Int64.compare m n = 0)
  | Lt -> word (Int64.compare m n < 0)
  | And -> Int64.logand m n
  | Or -> Int64.logor m n
  | Poke | Poke8 | Slot -> failwith (binop_to_string op ^ " needs a memory")
  | FAdd -> bits (float m +. float n)
  | FSub -> bits (float m -. float n)
  | FMul -> bits (float m *. float n)
  | FDiv -> bits (float m /. float n)
  | FEq -> word (float m = float n)
  | FLt -> word (float m < float n)

let eval_unop (op: unop) (m: int64) : int64 =
  match op with
    Not -> Int64.logxor m 1L
  | Words | Release | Peek | Peek8 ->
      failwith (unop_to_string op ^ " needs a memory")
  | Fork | Join -> failwith (unop_to_string op ^ " needs the compiled code")
  | Abort -> failwith ("aborted with code " ^ Int64.to_string m)
  | ToFloat -> Stdlib.Int64.bits_of_float (Stdlib.Int64.to_float m)
  | ToInt -> Stdlib.Int64.of_float (Stdlib.Int64.float_of_bits m)
  | OfBits | Bits -> m

(* ========================================================================= *)
(* Operands and what an if decides on                                        *)
(* ========================================================================= *)

(* The second operand of an operator or a comparison *)
type operand = Variable of Identifiers.Ident.t | Literal of int64

let operand_vars : operand -> Identifiers.Ident.t list = function
    Variable y -> [y] | Literal _ -> []

let map_operand (f: Identifiers.Ident.t -> Identifiers.Ident.t)
    : operand -> operand = function
    Variable y -> Variable (f y) | Literal n -> Literal n

let operand_to_string (var: Identifiers.Ident.t -> string) : operand -> string =
  function Variable y -> var y | Literal n -> Int64.to_string n

(** The word of an operand, where word gives the word of a variable *)
let operand_word (word: Identifiers.Ident.t -> int64) : operand -> int64 =
  function Variable y -> word y | Literal n -> n

(* On two ints, and on two floats: with a NaN neither holds *)
type relation = Equal | Less | FloatEqual | FloatLess

(** The first branch of an if is taken when its test holds *)
type test =
    Nonzero of Identifiers.Ident.t                       (* v is not 0 *)
  | Compare of relation * Identifiers.Ident.t * operand  (* x == y, x < y *)

(** The variables that a test reads *)
let test_vars : test -> Identifiers.Ident.t list = function
    Nonzero v -> [v]
  | Compare (_, x, y) -> x :: operand_vars y

(** The type of the variables that a test reads *)
let test_type : test -> ext_type = function
    Nonzero _ | Compare ((Equal | Less), _, _) -> Int
  | Compare ((FloatEqual | FloatLess), _, _) -> Float

(** A test with f applied to its variables *)
let map_test (f: Identifiers.Ident.t -> Identifiers.Ident.t) : test -> test =
  function
    Nonzero v -> Nonzero (f v)
  | Compare (r, x, y) -> Compare (r, f x, map_operand f y)

let test_to_string (var: Identifiers.Ident.t -> string) : test -> string =
  function
    Nonzero v -> var v
  | Compare (r, x, y) ->
      var x ^
      (match r with Equal | FloatEqual -> " == " | Less | FloatLess -> " < ") ^
      operand_to_string var y

(** Whether a test holds, where word gives the word of a variable *)
let eval_test (word: Identifiers.Ident.t -> int64) : test -> bool = function
    Nonzero v -> Int64.compare (word v) 0L <> 0
  | Compare (r, x, y) ->
      let n = operand_word word y in
      let float = Stdlib.Int64.float_of_bits in
      (match r with
        Equal -> Int64.compare (word x) n = 0
      | Less -> Int64.compare (word x) n < 0
      | FloatEqual -> float (word x) = float n
      | FloatLess -> float (word x) < float n)
