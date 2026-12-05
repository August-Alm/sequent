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
  (* Unsafe.poke(p)(v): the word v goes to address p *)
  | Poke
  (* Unsafe.poke8(p)(v): the low byte of v goes to address p *)
  | Poke8
  (* Unsafe.slot(a)(i): the address of word i after the first word of a *)
  | Slot

type unop =
    Not                          (* not(t) *)
  | Words                        (* Unsafe.words(n): the address of n new words, all 0 *)
  | Release                      (* Unsafe.release(p): gives the words at p back *)
  | Peek                         (* Unsafe.peek(p): the word at address p *)
  | Peek8                        (* Unsafe.peek8(p): the byte at address p, 0 to 255 *)
  | Abort                        (* Unsafe.abort(n): the program ends with status n *)

(** The types of the two operands and of the result *)
let binop_type = function
    Add | Sub | Mul | Div | Rem -> (Int, Int, Int)
  | Eq | Lt -> (Int, Int, Bool)
  | And | Or -> (Bool, Bool, Bool)
  | Poke | Poke8 | Slot -> (Int, Int, Int)

(** The type of the operand and of the result *)
let unop_type = function
    Not -> (Bool, Bool)
  | Words | Release | Peek | Peek8 | Abort -> (Int, Int)

let binop_to_string = function
    Add -> "+" | Sub -> "-" | Mul -> "*" | Div -> "/" | Rem -> "%"
  | Eq -> "==" | Lt -> "<" | And -> "&&" | Or -> "||"
  | Poke -> "Unsafe.poke" | Poke8 -> "Unsafe.poke8" | Slot -> "Unsafe.slot"

let unop_to_string = function
    Not -> "not"
  | Words -> "Unsafe.words" | Release -> "Unsafe.release" | Peek -> "Unsafe.peek"
  | Peek8 -> "Unsafe.peek8"
  | Abort -> "Unsafe.abort"

(** What an operator computes, on machine words. The operators on memory
    compute nothing: only a machine with a memory can run them. *)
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
  | Poke | Poke8 | Slot -> failwith (binop_to_string op ^ " needs a memory")

let eval_unop (op: unop) (m: int64) : int64 =
  match op with
    Not -> Int64.logxor m 1L
  | Words | Release | Peek | Peek8 ->
      failwith (unop_to_string op ^ " needs a memory")
  | Abort -> failwith ("aborted with code " ^ Int64.to_string m)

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

type relation = Equal | Less

(** The first branch of an if is taken when its test holds *)
type test =
    Nonzero of Identifiers.Ident.t                       (* v is not 0 *)
  | Compare of relation * Identifiers.Ident.t * operand  (* x == y, x < y *)

(** The variables that a test reads *)
let test_vars : test -> Identifiers.Ident.t list = function
    Nonzero v -> [v]
  | Compare (_, x, y) -> x :: operand_vars y

(** A test with f applied to its variables *)
let map_test (f: Identifiers.Ident.t -> Identifiers.Ident.t) : test -> test =
  function
    Nonzero v -> Nonzero (f v)
  | Compare (r, x, y) -> Compare (r, f x, map_operand f y)

let test_to_string (var: Identifiers.Ident.t -> string) : test -> string =
  function
    Nonzero v -> var v
  | Compare (r, x, y) ->
      var x ^ (match r with Equal -> " == " | Less -> " < ") ^
      operand_to_string var y

(** Whether a test holds, where word gives the word of a variable *)
let eval_test (word: Identifiers.Ident.t -> int64) : test -> bool = function
    Nonzero v -> Int64.compare (word v) 0L <> 0
  | Compare (r, x, y) ->
      let n = operand_word word y in
      (match r with
        Equal -> Int64.compare (word x) n = 0
      | Less -> Int64.compare (word x) n < 0)
