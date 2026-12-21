(**
  module: Aarch64.Code
  description:  Type definitions for the AARCCH64 encoding.
*)


module Register: sig
    type t
    val mk: int -> t
    val to_int: t -> int
    val equal: t -> t -> bool
    val reserved: int
    val places: int
    val location: int -> t
    val float_location: int -> t
    val float_temp: t
    val held: t
    val for_values: t list
    val temp: t
    val heap: t
    val free: t
    val closures: t
    val return1: t
    val return2: t
    val sp: t
    val scratch: t * t
    val float_scratch: t * t
    val is_slot: t -> bool
    val slot: t -> int
    val of_slot: int -> t
    val to_string: t -> string
    val float_string: t -> string
end = struct
  type t = int

  let mk n =
    if n < 0 then failwith "register number out of bounds"
    else n

  let to_int r = r

  let equal r1 r2 = (r1 = r2)

  (**
    - x2 is used for our purposes
    - x0 is a heap pointer to an object which we can directly overwrite
      AND the first part of the return value
    - x1 is a deferred-free-list pointer to objects which we have to free
      AND the second part of the return value
    - x30 is the list of the blocks that closures gave back, 0 if there
      is none
  *)
  let reserved = 3
  let temp: t = mk 2
  let heap: t = mk 0
  let free: t = mk 1
  let closures: t = mk 30
  let return1: t = mk 0
  let return2: t = mk 1

  (** The base of the words for values that have no register: see Slots.
      Compiled code moves it only around a call of C. *)
  let sp: t = mk 31

  (** For Slots alone: they hold nothing from one instruction to the next *)
  let scratch: t * t = (mk 28, mk 29)

  (** The same among the float registers, where C has its arguments *)
  let float_scratch: t * t = (mk 0, mk 1)

  (* A name from here on is a word of memory *)
  let first_slot = 32

  let is_slot r = r >= first_slot

  (** The number of the word, from 0 *)
  let slot r =
    if is_slot r then r - first_slot else failwith "a register is no word"

  let of_slot k = mk (first_slot + k)

  (** How many places for values are registers: X3 to X26 without X18,
      which the platform keeps and macOS clears whenever it switches
      threads. SEQ_PLACES makes them fewer, for tests. *)
  let places =
    match Option.bind (Sys.getenv_opt "SEQ_PLACES") int_of_string_opt with
      Some n when n >= 0 && n < 23 -> n
    | _ -> 23

  (** Place n for values: there is no last one. The places after the
      registers are words: of every three words two are for places, the
      third one for a float. *)
  let location n =
    if n < places then
      let r = reserved + n in
      mk (if r >= 18 then r + 1 else r)
    else
      let k = n - places in
      of_slot (3 * (k / 2) + k mod 2)

  (** Where the float of the value at position n is: in D16 and up, which
      a C function may overwrite, while the second place of the value is a
      register, and else in a word that no place has. The ints and the
      floats are moved apart, so they share no word. D31 is for
      exchanges. *)
  let float_location n =
    if 2 * n + 1 < places then mk (16 + n)
    else of_slot (3 * ((2 * n + 1 - places) / 2) + 2)

  let float_temp: t = mk 31

  (** A block waits here between its release and the store that takes it
      again: the place of no value *)
  let held: t = mk 27

  (** The registers that can hold a value *)
  let for_values: t list = List.init places location @ [held]

  let to_string r =
    if r = sp then "sp"
    else if is_slot r then "slot" ^ string_of_int (slot r)
    else "X" ^ string_of_int r

  let float_string r =
    if is_slot r then "slot" ^ string_of_int (slot r)
    else "D" ^ string_of_int r
end

(* Where a value of an external type is: an int in an integer register, a
  float in a float register *)
type place = X of Register.t | D of Register.t

module Offset = struct
  let jump_length n = 4 * n
  let address n = 8 * n
  let fields_per_block = 3  (* Increase to 8 to handle larger captured contexts *)
  let reference_count = address 0
  let next_element = address 0
  let code_pointer = address 1  (* For int consumers: method code address *)
  (* For destination-passed values, store the constructor tag at code_pointer offset
     since data types don't use the code_pointer slot *)
  let data_tag = address 1  (* offset 8, same as code_pointer *)
  let field1 i = address (2 + 2 * i)
  let field2 i = address (2 + 2 * i + 1)
  (* Sentinel value indicating tag should be loaded from memory (destination-passing).
     Used when alloc creates a value that will be filled in later. *)
  let alloc_sentinel = Int64.minus_one  (* -1 *)
  (* Sentinel value indicating tag AND block_ptr should be loaded from memory.
     Used when fill stores a compound value with its own block. *)
  let fill_sentinel = Int64.of_int (-2)  (* -2 *)
end

type instruction =
    ADD of Register.t * Register.t * Register.t
  (* rd = rn + (rm << shift) *)
  | ADDSL of Register.t * Register.t * Register.t * int
  | ADDI of Register.t * Register.t * int
  | SUB of Register.t * Register.t * Register.t
  | SUBI of Register.t * Register.t * int
  | MUL of Register.t * Register.t * Register.t
  | SDIV of Register.t * Register.t * Register.t
  | MSUB of Register.t * Register.t * Register.t * Register.t
  | AND of Register.t * Register.t * Register.t
  | ORR of Register.t * Register.t * Register.t
  | EORI of Register.t * Register.t * int
  | B of string
  | BR of Register.t
  | ADR of Register.t * string
  | MOVR of Register.t * Register.t
  | MOVI of Register.t * Stdint.int64
  | LDR of Register.t * Register.t * int
  | STR of Register.t * Register.t * int
  (* 0 to an address *)
  | STRZ of Register.t * int
  (* The byte at an address, as a word *)
  | LDRB of Register.t * Register.t * int
  (* The low byte of a word to an address *)
  | STRB of Register.t * Register.t * int
  (* On the float registers: Dd = Dn, and Dd = Dn op Dm *)
  | FMOVR of Register.t * Register.t
  | FADD of Register.t * Register.t * Register.t
  | FSUB of Register.t * Register.t * Register.t
  | FMUL of Register.t * Register.t * Register.t
  | FDIV of Register.t * Register.t * Register.t
  (* The flags of comparing Dn with Dm: with a NaN, neither equal nor less *)
  | FCMP of Register.t * Register.t
  (* 1 if the last float comparison found the first operand less, else 0 *)
  | CSETMI of Register.t
  (* A float register from and to an address in an integer register *)
  | LDRD of Register.t * Register.t * int
  | STRD of Register.t * Register.t * int
  (* The bits of a float: Xd = Dn, and Dd = Xn *)
  | FMOVXD of Register.t * Register.t
  | FMOVDX of Register.t * Register.t
  (* Dd = the int Xn as a float, and Xd = the float Dn without its fraction *)
  | SCVTF of Register.t * Register.t
  | FCVTZS of Register.t * Register.t
  | CMPR of Register.t * Register.t
  | CMPI of Register.t * int
  (* 1 if the last comparison found its operands equal, else 0 *)
  | CSETEQ of Register.t
  (* 1 if the last comparison found the first operand less, else 0 *)
  | CSETLT of Register.t
  | BEQ of string
  | BNE of string
  | BLT of string
  | BGE of string
  (* Taken unless the last float comparison found the first operand less *)
  | BPL of string
  | LAB of string
  (* A call of a C function: its name, where the arguments are, where the
    result goes, and the registers that are in use and have to survive the
    call *)
  | CALL of string * place list * place * place list
  (* No instruction: of the registers for values, the scratch one and the
    held one, only these hold something that is read later. For
    Late_moves, which takes it out. *)
  | LIVE of Register.t list
  (* A move as MOVR. Late_moves makes it at once, into the register that
    the target has, if nothing else is there: before a label where another
    path comes in that writes the target. *)
  | PUT of Register.t * Register.t
  (* Where the lists have run out, in a program with threads. Before:
    heap is the start of the memory that was never used, free and
    closures are 0. After: heap is the next block to take and free the
    list of those to erase, as when the memory is taken; but the driver
    may have blocks that another thread gave back, and they come first,
    and it may make several blocks of the memory at once. No other
    register changes. *)
  | MORE

type code = instruction list

(* The functions of the driver that compiled code calls *)
module Runtime = struct
  let alloc = "seq_alloc"
  let free = "seq_free"
  let abort = "seq_abort"
  let own = "seq_own"
  (* The functions that Par calls: for the abstract machine, and the
    first one tells that a program runs jobs *)
  let par_run = "seq_par_run"
  let par_fork = "seq_par_fork"
  let par_full = "seq_par_full"
  let par_wait = "seq_par_wait"
  let par_put = "seq_par_put"
end

module Code = struct

  (** How many words above sp the code reads and writes: see Slots *)
  let slot_words (code: code) : int =
    let of_place = function
        X r | D r -> if Register.is_slot r then Register.slot r + 1 else 0 in
    List.fold_left (fun words i ->
      max words (match i with
        (LDR (_, base, offset) | STR (_, base, offset)
        | LDRD (_, base, offset) | STRD (_, base, offset))
          when Register.equal base Register.sp ->
          offset / 8 + 1
      | CALL (_, args, res, _) ->
          List.fold_left max (of_place res) (List.map of_place args)
      | _ -> 0)) 0 code

  (** A constant in 16-bit chunks: the first one that is not 0 clears the
      rest of the register, the others are set one by one.
      Treats values as unsigned bit patterns for encoding. *)
  let emit_movi rd imm =
    let x = Register.to_string in
    let chunk n = Int64.(to_int (logand (shift_right_logical imm (16 * n)) 0xFFFFL)) in
    let set = List.filter (fun n -> chunk n <> 0) [0; 1; 2; 3] in
    match set with
      [] | [0] -> Printf.sprintf "MOV %s, %d" (x rd) (chunk 0)
    (* One instruction for a small negative number: the assembler makes it *)
    | _ when Int64.compare imm 0L < 0 && Int64.compare imm (-65536L) >= 0 ->
        Printf.sprintf "MOV %s, %Ld" (x rd) imm
    | first :: rest ->
        String.concat "\n"
          (Printf.sprintf "MOVZ %s, %d, LSL #%d" (x rd) (chunk first) (16 * first) ::
           List.map (fun n ->
             Printf.sprintf "MOVK %s, %d, LSL #%d" (x rd) (chunk n) (16 * n)) rest)

  (** A call of a C function. C keeps X19 to X29; whatever else is in use
      is pushed around the call, all float registers that are in use among
      it. Pairs keep the stack aligned: an odd register is pushed twice and
      popped into the scratch register too. The result register is not in
      use and not a scratch register.
      The ints go to X0, X1, ..: by plain moves, or over the stack if a
      move would overwrite an argument that is still to be moved. The
      floats go to D0, D1, .., which hold no values. A value that is in a
      word (see Slots) is read from there as an argument, is written
      there as the result, and needs no push. *)
  let emit_call name args res live =
    let x = Register.to_string in
    let d = Register.float_string in
    let ints = List.filter_map (function X r -> Some r | D _ -> None) in
    let floats = List.filter_map (function D r -> Some r | X _ -> None) in
    let overwritten r = Register.to_int r < 18 || Register.to_int r = 30 in
    let rec pairs = function
        a :: b :: rest -> (a, b) :: pairs rest
      | [a] -> [(a, a)]
      | [] -> []
    in
    (* A value in a word stays there over the call *)
    let in_register r = not (Register.is_slot r) in
    let saved =
      pairs (List.filter overwritten (List.filter in_register (ints live))) in
    let saved_floats = pairs (List.filter in_register (floats live)) in
    (* The word of a value, from where sp is between the pushes and the
      pops *)
    let word r =
      Offset.address (Register.slot r)
      + 16 * (List.length saved + List.length saved_floats) in
    let push name (a, b) =
      Printf.sprintf "STP %s, %s, [sp, -16]!" (name a) (name b) in
    let pop name temp (a, b) =
      Printf.sprintf "LDP %s, %s, [sp], 16" (name a)
        (name (if Register.equal a b then temp else b)) in
    let targets = List.mapi (fun i arg -> (Register.mk i, arg)) (ints args) in
    let (from_words, from_registers) =
      List.partition (fun (_, arg) -> Register.is_slot arg) targets in
    let clash =
      List.exists (fun (t, arg) -> Register.to_int arg < Register.to_int t)
        from_registers in
    (* The words are read last: no register that is still to be moved is
      their target then *)
    let moves =
      (if clash then
        List.map (fun (_, arg) ->
          Printf.sprintf "STR %s, [sp, -16]!" (x arg)) from_registers @
        List.rev_map (fun (t, _) ->
          Printf.sprintf "LDR %s, [sp], 16" (x t)) from_registers
      else
        List.map (fun (t, arg) ->
          Printf.sprintf "MOV %s, %s" (x t) (x arg)) from_registers) @
      List.map (fun (t, arg) ->
        Printf.sprintf "LDR %s, [sp, %d]" (x t) (word arg)) from_words
    in
    let float_moves = List.mapi (fun i arg ->
      if Register.is_slot arg then
        Printf.sprintf "LDR %s, [sp, %d]" (d (Register.mk i)) (word arg)
      else Printf.sprintf "FMOV %s, %s" (d (Register.mk i)) (d arg)
    ) (floats args) in
    String.concat "\n"
      (List.map (push x) saved @
       List.map (push d) saved_floats @
       moves @
       float_moves @
       [ "BL C(" ^ name ^ ")"
       ; (match res with
           X r when Register.is_slot r ->
             Printf.sprintf "STR %s, [sp, %d]" (x Register.return1) (word r)
         | X r -> Printf.sprintf "MOV %s, %s" (x r) (x Register.return1)
         | D r when Register.is_slot r ->
             Printf.sprintf "STR %s, [sp, %d]" (d (Register.mk 0)) (word r)
         | D r -> Printf.sprintf "FMOV %s, %s" (d r) (d (Register.mk 0)))
       ] @
       List.rev_map (pop d Register.float_temp) saved_floats @
       List.rev_map (pop x Register.temp) saved)

  let emit =
    let x rd = Register.to_string rd in
    let w rd = "W" ^ string_of_int (Register.to_int rd) in
    let d rd = Register.float_string rd in
    function
      ADD (rd, rn, rm) -> Printf.sprintf "ADD %s, %s, %s" (x rd) (x rn) (x rm)
    | ADDSL (rd, rn, rm, shift) ->
        Printf.sprintf "ADD %s, %s, %s, LSL #%d" (x rd) (x rn) (x rm) shift
    | ADDI (rd, rn, imm) -> Printf.sprintf "ADD %s, %s, %d" (x rd) (x rn) imm
    | SUB (rd, rn, rm) -> Printf.sprintf "SUB %s, %s, %s" (x rd) (x rn) (x rm)
    | SUBI (rd, rn, imm) -> Printf.sprintf "SUB %s, %s, %d" (x rd) (x rn) imm
    | MUL (rd, rn, rm) -> Printf.sprintf "MUL %s, %s, %s" (x rd) (x rn) (x rm)
    | SDIV (rd, rn, rm) -> Printf.sprintf "SDIV %s, %s, %s" (x rd) (x rn) (x rm)
    | MSUB (rd, rn, rm1, rm2) -> Printf.sprintf "MSUB %s, %s, %s, %s" (x rd) (x rn) (x rm1) (x rm2)
    | AND (rd, rn, rm) -> Printf.sprintf "AND %s, %s, %s" (x rd) (x rn) (x rm)
    | ORR (rd, rn, rm) -> Printf.sprintf "ORR %s, %s, %s" (x rd) (x rn) (x rm)
    | EORI (rd, rn, imm) -> Printf.sprintf "EOR %s, %s, %d" (x rd) (x rn) imm
    | B label -> Printf.sprintf "B %s" label
    | BR reg -> Printf.sprintf "BR %s" (x reg)
    | ADR (reg, label) -> Printf.sprintf "ADR %s, %s" (x reg) label
    | MOVR (rd, rs) -> Printf.sprintf "MOV %s, %s" (x rd) (x rs)
    | MOVI (rd, imm) -> emit_movi rd imm
    | LDR (rt, rn, offset) -> Printf.sprintf "LDR %s, [%s, %d]" (x rt) (x rn) offset
    | STR (rt, rn, offset) -> Printf.sprintf "STR %s, [%s, %d]" (x rt) (x rn) offset
    | STRZ (rn, offset) -> Printf.sprintf "STR XZR, [%s, %d]" (x rn) offset
    | LDRB (rt, rn, offset) -> Printf.sprintf "LDRB %s, [%s, %d]" (w rt) (x rn) offset
    | STRB (rt, rn, offset) -> Printf.sprintf "STRB %s, [%s, %d]" (w rt) (x rn) offset
    | FMOVR (rd, rn) -> Printf.sprintf "FMOV %s, %s" (d rd) (d rn)
    | FADD (rd, rn, rm) -> Printf.sprintf "FADD %s, %s, %s" (d rd) (d rn) (d rm)
    | FSUB (rd, rn, rm) -> Printf.sprintf "FSUB %s, %s, %s" (d rd) (d rn) (d rm)
    | FMUL (rd, rn, rm) -> Printf.sprintf "FMUL %s, %s, %s" (d rd) (d rn) (d rm)
    | FDIV (rd, rn, rm) -> Printf.sprintf "FDIV %s, %s, %s" (d rd) (d rn) (d rm)
    | FCMP (rn, rm) -> Printf.sprintf "FCMP %s, %s" (d rn) (d rm)
    | CSETMI rd -> Printf.sprintf "CSET %s, MI" (x rd)
    | LDRD (rt, rn, offset) -> Printf.sprintf "LDR %s, [%s, %d]" (d rt) (x rn) offset
    | STRD (rt, rn, offset) -> Printf.sprintf "STR %s, [%s, %d]" (d rt) (x rn) offset
    | FMOVXD (rd, rn) -> Printf.sprintf "FMOV %s, %s" (x rd) (d rn)
    | FMOVDX (rd, rn) -> Printf.sprintf "FMOV %s, %s" (d rd) (x rn)
    | SCVTF (rd, rn) -> Printf.sprintf "SCVTF %s, %s" (d rd) (x rn)
    | FCVTZS (rd, rn) -> Printf.sprintf "FCVTZS %s, %s" (x rd) (d rn)
    | CMPR (rn, rm) -> Printf.sprintf "CMP %s, %s" (x rn) (x rm)
    | CMPI (rn, imm) -> Printf.sprintf "CMP %s, %d" (x rn) imm
    | CSETEQ rd -> Printf.sprintf "CSET %s, EQ" (x rd)
    | CSETLT rd -> Printf.sprintf "CSET %s, LT" (x rd)
    | BEQ label -> Printf.sprintf "BEQ %s" label
    | BNE label -> Printf.sprintf "BNE %s" label
    | BLT label -> Printf.sprintf "BLT %s" label
    | BGE label -> Printf.sprintf "BGE %s" label
    | BPL label -> Printf.sprintf "BPL %s" label
    | LAB label -> Printf.sprintf "\n%s:" label
    | CALL (name, args, res, live) -> emit_call name args res live
    | LIVE live ->
        "// live: " ^ String.concat ", " (List.map x live)
    | PUT (rd, rm) -> Printf.sprintf "MOV %s, %s" (x rd) (x rm)
    (* The call leaves its return address where the list of closures is *)
    | MORE ->
        Printf.sprintf "BL more_blocks\nMOV %s, XZR" (x Register.closures)

  let emit_all code = String.concat "\n" (List.map emit code)

  (* C(name) is the symbol of a C function: with an underscore on macOS *)
  let header name =
    "// To create an executable:\n" ^
    "// $ gcc -c -x assembler-with-cpp -o " ^ name ^ ".aarch64.o " ^ name ^ ".aarch64.asm\n" ^
    "// $ gcc -o " ^ name ^ " path/to/aarch64-infrastructure/driver.c " ^ name ^ ".aarch64.o\n" ^
    "#ifdef __APPLE__\n" ^
    "#define C(name) _##name\n" ^
    "#else\n" ^
    "#define C(name) name\n" ^
    "#endif"

  (** sp down or up by so many bytes: in the two steps that an
      instruction takes them in *)
  let move_sp (op: string) (bytes: int) : string =
    let low = bytes land 0xFFF in
    (if bytes - low > 0 then Printf.sprintf "%s sp, sp, %d\n" op (bytes - low)
     else "") ^
    (if low > 0 then Printf.sprintf "%s sp, sp, %d\n" op low else "")

  (** A register, by its name, to a place for values *)
  let to_place (place: Register.t) (source: string) : string =
    if Register.is_slot place then
      Printf.sprintf "STR %s, [sp, %d]" source
        (Offset.address (Register.slot place))
    else "MOV " ^ Register.to_string place ^ "," ^ source

  (** The parameters of main come in X1, X2, ..: each goes to the second
      place of its value, the last one first, which overwrites none that
      is still to go *)
  let move_params n =
    if n > 7 then failwith "too many arguments for main";
    String.concat "\n" (List.init n (fun i ->
      let k = n - i in
      to_place (Register.location (2 * k - 1)) ("X" ^ string_of_int k)))

  (** area: the bytes for the words of values, which are above sp while
      the program runs *)
  let setup arg_num area =
    ".text\n" ^
    "  .global asm_main0, _asm_main0\n" ^
    "  .global asm_main1, _asm_main1\n" ^
    "  .global asm_main2, _asm_main2\n" ^
    "  .global asm_main3, _asm_main3\n" ^
    "  .global asm_main4, _asm_main4\n" ^
    "  .global asm_main5, _asm_main5\n" ^
    "  .global asm_main6, _asm_main6\n" ^
    "  .global asm_main7, _asm_main7\n" ^
    "asm_main0:\n" ^
    "_asm_main0:\n" ^
    "asm_main1:\n" ^
    "_asm_main1:\n" ^
    "asm_main2:\n" ^
    "_asm_main2:\n" ^
    "asm_main3:\n" ^
    "_asm_main3:\n" ^
    "asm_main4:\n" ^
    "_asm_main4:\n" ^
    "asm_main5:\n" ^
    "_asm_main5:\n" ^
    "asm_main6:\n" ^
    "_asm_main6:\n" ^
    "asm_main7:\n" ^
    "_asm_main7:\n" ^
    "// setup\n" ^
    "// save registers\n" ^
    "STR X16, [sp, -16]!\n" ^
    "STR X17, [sp, -16]!\n" ^
    "STR X18, [sp, -16]!\n" ^
    "STR X19, [sp, -16]!\n" ^
    "STR X20, [sp, -16]!\n" ^
    "STR X21, [sp, -16]!\n" ^
    "STR X22, [sp, -16]!\n" ^
    "STR X23, [sp, -16]!\n" ^
    "STR X24, [sp, -16]!\n" ^
    "STR X25, [sp, -16]!\n" ^
    "STR X26, [sp, -16]!\n" ^
    "STR X27, [sp, -16]!\n" ^
    "STR X28, [sp, -16]!\n" ^
    "STR X29, [sp, -16]!\n" ^
    "STR X30, [sp, -16]!\n" ^
    move_sp "SUB" area ^
    "\n" ^
    "// move parameters into place\n" ^
    move_params arg_num ^
    "\n" ^
    "// a parameter has no block: main() has one of type unit, and drops it\n" ^
    String.concat "" (List.init arg_num (fun i ->
      to_place (Register.location (2 * i)) "XZR" ^ "\n")) ^
    "// initialize free pointer\n" ^
    "MOV " ^ Register.to_string Register.free ^ "," ^ Register.to_string Register.heap ^
    "\n" ^
    "ADD " ^ Register.to_string Register.free ^ "," ^ Register.to_string Register.free ^ "," ^ string_of_int (Offset.field1 Offset.fields_per_block) ^
    "\n" ^
    "// no closure has given a block back\n" ^
    "MOV " ^ Register.to_string Register.closures ^ ",XZR"

  let cleanup area =
    "// cleanup\n" ^
    "cleanup:" ^
    "\n" ^
    move_sp "ADD" area ^
    "// restore registers\n" ^
    "LDR X30, [sp], 16\n" ^
    "LDR X29, [sp], 16\n" ^
    "LDR X28, [sp], 16\n" ^
    "LDR X27, [sp], 16\n" ^
    "LDR X26, [sp], 16\n" ^
    "LDR X25, [sp], 16\n" ^
    "LDR X24, [sp], 16\n" ^
    "LDR X23, [sp], 16\n" ^
    "LDR X22, [sp], 16\n" ^
    "LDR X21, [sp], 16\n" ^
    "LDR X20, [sp], 16\n" ^
    "LDR X19, [sp], 16\n" ^
    "LDR X18, [sp], 16\n" ^
    "LDR X17, [sp], 16\n" ^
    "LDR X16, [sp], 16\n" ^
    "RET"

  (** The entry of a job of Par, which the driver calls as
        int64_t asm_thread(void* lists, int64_t block, int64_t code, int64_t arg)
      with the address of three words: the lists of blocks that the job
      has in the registers heap, free and closures. They are on the stack
      while the code at the label thread calls the function that the block
      and the code are, on the argument: see Compile_aarch64.thread_entry.
      The function comes back to thread_end with its result in the
      register of an int that is alone; the lists as they are then go back
      to the three words. A program that runs no jobs has no label thread,
      and nothing calls this. area: as for setup; a job has its own words,
      below what the code that runs it has on the stack. *)
  let thread ~(jobs: bool) ~(area: int) =
    let x = Register.to_string in
    let saved = List.init 15 (fun i -> 16 + i) in
    let result = Register.location 1 in
    "  .global asm_thread, _asm_thread\n" ^
    "asm_thread:\n" ^
    "_asm_thread:\n" ^
    if not jobs then "RET"
    else
      String.concat "" (List.map (fun n ->
        Printf.sprintf "STR X%d, [sp, -16]!\n" n) saved) ^
      "STR " ^ x Register.heap ^ ", [sp, -16]!\n" ^
      move_sp "SUB" area ^
      "B thread\n" ^
      "thread_end:\n" ^
      Printf.sprintf "LDR %s, [sp, %d]\n" (x Register.temp) area ^
      "STR " ^ x Register.heap ^ ", [" ^ x Register.temp ^ ", 0]\n" ^
      "STR " ^ x Register.free ^ ", [" ^ x Register.temp ^ ", 8]\n" ^
      "STR " ^ x Register.closures ^ ", [" ^ x Register.temp ^ ", 16]\n" ^
      (if Register.is_slot result then
        Printf.sprintf "LDR X0, [sp, %d]\n"
          (Offset.address (Register.slot result))
       else "MOV X0, " ^ x result ^ "\n") ^
      move_sp "ADD" (area + 16) ^
      String.concat "" (List.rev_map (fun n ->
        Printf.sprintf "LDR X%d, [sp], 16\n" n) saved) ^
      "RET"

  (** What MORE calls: asks the driver for blocks, as
        struct { int64_t heap; int64_t free; }
          seq_blocks(int64_t unused, int64_t bytes)
      with the start of the memory that was never used and the size of a
      block. What comes back is the next block to take, the first of a
      list, and the blocks to erase, which are that memory or what is
      left of it. Every register that compiled code has values in, and
      that C may overwrite, is kept. *)
  let more_blocks =
    let pairs name numbers =
      List.map (fun n -> (name n, name (n + 1))) numbers in
    let kept =
      pairs (Printf.sprintf "X%d") [2; 4; 6; 8; 10; 12; 14; 16]
      @ pairs (Printf.sprintf "D%d")
          [0; 2; 4; 6; 16; 18; 20; 22; 24; 26; 28; 30] in
    let bytes = Offset.field1 Offset.fields_per_block in
    String.concat "\n"
      ([ "more_blocks:"
       ; "STP X29, X30, [sp, -16]!" ]
       @ List.map (fun (a, b) ->
           Printf.sprintf "STP %s, %s, [sp, -16]!" a b) kept
       @ [ Printf.sprintf "MOV X1, %d" bytes
         ; "BL C(seq_blocks)" ]
       @ List.rev_map (fun (a, b) ->
           Printf.sprintf "LDP %s, %s, [sp], 16" a b) kept
       @ [ "LDP X29, X30, [sp], 16"
         ; "RET" ])

  let into_aarch64_routine name prog arg_num =
    let jobs = List.mem (LAB "thread") prog in
    let area = 16 * ((slot_words prog + 1) / 2) in
    header name ^
    "\n\n" ^
    setup arg_num area ^ "\n\n" ^
    " // actual code" ^
    emit_all prog ^
    "\n" ^
    cleanup area ^
    "\n\n" ^
    thread ~jobs ~area ^
    (if List.mem MORE prog then "\n\n" ^ more_blocks else "")

end