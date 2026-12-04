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

type ext_value =
    IntVal of int64
  | BoolVal of bool

let type_of = function
    IntVal _ -> Int
  | BoolVal _ -> Bool

(** The machine word of a value: true is 1, false is 0 *)
let word_of_value = function
    IntVal n -> n
  | BoolVal b -> if b then 1L else 0L

(** Convert ext_type to string *)
let ext_type_to_string = function
    Int -> "int"
  | Bool -> "bool"

(** Convert ext_value to string *)
let ext_value_to_string = function
  | IntVal x -> Int64.to_string x
  | BoolVal b -> string_of_bool b

(* ========================================================================= *)
(* Builtin operators on external values                                      *)
(* ========================================================================= *)

type binop =
    Add | Sub | Mul | Div | Rem  (* t + u, t - u, t * u, t / u, t % u *)
  | Eq | Lt                      (* t == u, t < u *)
  | And | Or                     (* t && u, t || u; both operands are evaluated *)

type unop =
    Not                          (* not(t) *)

(** The types of the two operands and of the result *)
let binop_type = function
    Add | Sub | Mul | Div | Rem -> (Int, Int, Int)
  | Eq | Lt -> (Int, Int, Bool)
  | And | Or -> (Bool, Bool, Bool)

(** The type of the operand and of the result *)
let unop_type = function
    Not -> (Bool, Bool)

let binop_to_string = function
    Add -> "+" | Sub -> "-" | Mul -> "*" | Div -> "/" | Rem -> "%"
  | Eq -> "==" | Lt -> "<" | And -> "&&" | Or -> "||"

let unop_to_string = function
    Not -> "not"

(** What an operator computes, on machine words *)
let eval_binop (op: binop) (m: int64) (n: int64) : int64 =
  let word b = if b then 1L else 0L in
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

let eval_unop (op: unop) (m: int64) : int64 =
  match op with
    Not -> Int64.logxor m 1L
