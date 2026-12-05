(**
  module Aarch64.Semantics
  description: Abstract machine semantics for a subset of AARCH64.
*)

open Code
open Stdint

(** What the runtime of the driver has handed out. Its addresses are far
    above the blocks, and an access there has to be inside a live
    allocation. *)
type runtime =
  { mutable next: int                (* Address of the next allocation *)
  ; mutable live: (int * int) list   (* Address and words of each live one *)
  ; contents: (int, int) Hashtbl.t   (* The bytes that were written, by address *)
  ; output: Buffer.t                 (* What was written to the outputs *)
  }

let runtime_base = 1 lsl 40

(** Machine state *)
type state =
  { code: code               (* The program *)
  ; counter: int             (* Program counter *)
  ; registers: int array     (* 31 registers holding integer values *)
  ; memory: int array        (* Memory as growable array *)
  ; runtime: runtime         (* The allocations of the runtime *)
  ; o_flag: bool             (* Overflow flag *)
  ; s_flag: bool             (* Sign flag *)
  ; z_flag: bool             (* Zero flag *)
  }

(** Get register value *)
let get (regs: int array) (r: Register.t) : int =
  regs.(Register.to_int r)

(** Set register value *)
let set (regs: int array) (r: Register.t) (v: int) : unit =
  regs.(Register.to_int r) <- v

(** Fetch instruction at counter position.
    Labels don't count toward address; each real instruction is 4 bytes. *)
let rec fetch_at (code: code) (counter: int) : instruction =
  match code with
    [] -> failwith ("jumped beyond instructions " ^ string_of_int counter)
  | LAB _ :: rest -> fetch_at rest counter
  | instr :: _ when counter = 0 -> instr
  | _ :: rest when counter >= 4 -> fetch_at rest (counter - 4)
  | _ -> failwith ("jumped between instructions " ^ string_of_int counter)

(* Debug version that tracks original counter *)
let fetch_at_debug (code: code) (counter: int) : instruction =
  let original = counter in
  let rec aux code cnt =
    match code with
      [] -> failwith (Printf.sprintf "jumped beyond instructions (original PC=%d, remaining=%d)" original cnt)
    | LAB _ :: rest -> aux rest cnt
    | instr :: _ when cnt = 0 -> instr
    | _ :: rest when cnt >= 4 -> aux rest (cnt - 4)
    | _ -> failwith ("jumped between instructions " ^ string_of_int cnt)
  in
  aux code counter

(** Get counter value for a label *)
let get_counter (code: code) (label: string) : int =
  let label = if label = "cleanup" then "lab0" else label in
  let rec aux code acc =
    match code with
      [] -> failwith ("label " ^ label ^ " not found")
    | LAB l :: rest -> 
        if l = label then acc 
        else aux rest acc
    | _ :: rest -> aux rest (acc + 4)
  in
  aux code 0

(** Load from memory at address *)
let load (mem: int array) (addr: int) : int =
  if addr < 0 || addr >= Array.length mem then 0
  else mem.(addr)

(** Store to memory at address (grows memory if needed) *)
let store (mem: int array ref) (addr: int) (value: int) : unit =
  if addr < 0 then failwith "negative memory address"
  else if addr >= Array.length !mem then begin
    let new_size = max (addr + 1) (2 * Array.length !mem) in
    let new_mem = Array.make new_size 0 in
    Array.blit !mem 0 new_mem 0 (Array.length !mem);
    mem := new_mem
  end;
  (!mem).(addr) <- value

(** An access of that many bytes has to be inside a live allocation of the
    runtime, and one of a word at a word of it *)
let allocated (rt: runtime) (addr: int) (bytes: int) : unit =
  if not (List.exists (fun (start, words) ->
      start <= addr && addr + bytes <= start + 8 * words
      && (bytes < 8 || (addr - start) mod 8 = 0)
    ) rt.live)
  then failwith (Printf.sprintf "access outside of a live allocation (offset %d)"
    (addr - runtime_base))

(** The byte at an address of the runtime *)
let read_byte (rt: runtime) (addr: int) : int =
  allocated rt addr 1;
  Option.value (Hashtbl.find_opt rt.contents addr) ~default:0

let write_byte (rt: runtime) (addr: int) (value: int) : unit =
  allocated rt addr 1;
  Hashtbl.replace rt.contents addr (value land 255)

(** Load from the blocks or from an allocation of the runtime, where a word
    is eight bytes, the lowest first *)
let read (st: state) (mem: int array) (addr: int) : int =
  if addr >= runtime_base then begin
    allocated st.runtime addr 8;
    List.fold_left (fun word i ->
      (word lsl 8) lor read_byte st.runtime (addr + i)) 0 [7; 6; 5; 4; 3; 2; 1; 0]
  end else load mem addr

(** Store to the blocks or to an allocation of the runtime *)
let write (st: state) (mem: int array ref) (addr: int) (value: int) : unit =
  if addr >= runtime_base then begin
    allocated st.runtime addr 8;
    List.iter (fun i ->
      write_byte st.runtime (addr + i) (value asr (8 * i))) [0; 1; 2; 3; 4; 5; 6; 7]
  end else store mem addr value

(** What a C function does with its arguments: those of the driver, and
    write to one of the two outputs *)
let call_runtime (rt: runtime) (name: string) (args: int list) : int =
  match args with
    [words] when name = Runtime.alloc ->
      if words < 0 then failwith "negative size of an allocation";
      let start = rt.next in
      (* One word apart, so that the word after an allocation is not one *)
      rt.next <- start + 8 * (words + 1);
      rt.live <- (start, words) :: rt.live;
      start
  | [addr] when name = Runtime.free ->
      if not (List.mem_assoc addr rt.live) then
        failwith "release of an address that is not allocated";
      rt.live <- List.remove_assoc addr rt.live;
      0
  | [code] when name = Runtime.abort ->
      failwith (Printf.sprintf "aborted with code %d" code)
  | [fd; addr; bytes] when name = "write" ->
      if fd <> 1 && fd <> 2 then
        failwith (Printf.sprintf "write to file descriptor %d" fd);
      if bytes < 0 then failwith "write of a negative number of bytes";
      for i = 0 to bytes - 1 do
        Buffer.add_char rt.output (Char.chr (read_byte rt (addr + i)))
      done;
      bytes
  | _ when List.mem name [Runtime.alloc; Runtime.free; Runtime.abort; "write"] ->
      failwith (Printf.sprintf "%s called with %d arguments" name
        (List.length args))
  | _ -> failwith ("unknown C function: " ^ name)


(* Trace mode - disabled *)
let trace_enabled = ref false
let trace_target = 6625
let trace_x6_value = 3
let trace_x2_value = 3
let trace_x8_value = 3

(** Execute one instruction, return new state *)
let step (st: state) (mem_ref: int array ref) (step_count: int) : state =
  let instr = fetch_at_debug st.code st.counter in
  (* Trace when the target value appears *)
  let trace_check () =
    if !trace_enabled then begin
      for i = 0 to 15 do
        if st.registers.(i) = trace_target then
          Printf.eprintf "TRACE[%d]: X%d = %d at PC %d\n" step_count i trace_target st.counter
      done
    end
  in
  trace_check ();
  match instr with
  | ADD (rd, rs1, rs2) ->
      let r1 = get st.registers rs1 in
      let r2 = get st.registers rs2 in
      let result = r1 + r2 in
      if !trace_enabled && result = trace_target then
        Printf.eprintf "TRACE: ADD %s = %d + %d = %d at PC %d\n"
          (Register.to_string rd) r1 r2 result st.counter;
      set st.registers rd result;
      { st with counter = st.counter + 4 }

  | ADDSL (rd, rs1, rs2, shift) ->
      set st.registers rd (get st.registers rs1 + (get st.registers rs2 lsl shift));
      { st with counter = st.counter + 4 }
  
  | ADDI (rd, rs1, imm) ->
      let r1 = get st.registers rs1 in
      let result = r1 + imm in
      if !trace_enabled && result = trace_target then
        Printf.eprintf "TRACE: ADDI %s = %d + %d = %d at PC %d\n"
          (Register.to_string rd) r1 imm result st.counter;
      set st.registers rd result;
      { st with counter = st.counter + 4 }

  | SUB (rd, rs1, rs2) ->
      set st.registers rd (get st.registers rs1 - get st.registers rs2);
      { st with counter = st.counter + 4 }
  
  | SUBI (rd, rs1, imm) ->
      let r1 = get st.registers rs1 in
      let result = r1 - imm in
      if !trace_enabled && result = trace_target then
        Printf.eprintf "TRACE: SUBI %s = %d - %d = %d at PC %d\n"
          (Register.to_string rd) r1 imm result st.counter;
      set st.registers rd result;
      { st with counter = st.counter + 4 }
  
  | MUL (rd, rs1, rs2) ->
      set st.registers rd (get st.registers rs1 * get st.registers rs2);
      { st with counter = st.counter + 4 }
  
  | SDIV (rd, rs1, rs2) ->
      set st.registers rd (get st.registers rs1 / get st.registers rs2);
      { st with counter = st.counter + 4 }
  
  | MSUB (rd, rs1, rs2, rs3) ->
      (* rd = rs3 - rs1 * rs2 *)
      set st.registers rd (get st.registers rs3 - (get st.registers rs1 * get st.registers rs2));
      { st with counter = st.counter + 4 }

  | AND (rd, rs1, rs2) ->
      set st.registers rd (get st.registers rs1 land get st.registers rs2);
      { st with counter = st.counter + 4 }

  | ORR (rd, rs1, rs2) ->
      set st.registers rd (get st.registers rs1 lor get st.registers rs2);
      { st with counter = st.counter + 4 }

  | EORI (rd, rs, imm) ->
      set st.registers rd (get st.registers rs lxor imm);
      { st with counter = st.counter + 4 }
  
  | B label ->
      { st with counter = get_counter st.code label }
  
  | BR r ->
      let target = get st.registers r in
      if target mod 4 <> 0 then begin
        Printf.eprintf "\nDEBUG BR failure:\n";
        Printf.eprintf "  PC=%d, target=%d from %s\n" st.counter target (Register.to_string r);
        Printf.eprintf "  Registers:\n";
        for i = 0 to 15 do
          Printf.eprintf "    X%d=%d" i st.registers.(i);
          if i mod 4 = 3 then Printf.eprintf "\n"
        done;
        (* Check memory around the bad target value *)
        let target_block = (target / 64) * 64 in
        Printf.eprintf "  Memory around target %d (block %d):\n" target target_block;
        for b = max 0 (target_block - 128) to min (Array.length st.memory - 64) (target_block + 128) do
          if b mod 64 = 0 && b + 64 <= Array.length st.memory then begin
            Printf.eprintf "    [%d]: " b;
            for i = 0 to 7 do
              Printf.eprintf "%d " st.memory.(b + i * 8)
            done;
            Printf.eprintf "\n"
          end
        done;
        (* Check memory around X3, X4 *)
        Printf.eprintf "  Memory around X3=%d X4=%d:\n" st.registers.(3) st.registers.(4);
        List.iter (fun addr ->
          let base = (addr / 64) * 64 in
          if base >= 0 && base + 64 <= Array.length st.memory then begin
            Printf.eprintf "    [%d]: " base;
            for i = 0 to 7 do
              Printf.eprintf "%d " st.memory.(base + i * 8)
            done;
            Printf.eprintf "\n"
          end
        ) [st.registers.(3); st.registers.(4)];
        failwith (Printf.sprintf "BR %s: unaligned jump to %d (from PC %d)" 
          (Register.to_string r) target st.counter)
      end;
      { st with counter = target }

  | ADR (rd, label) ->
      let addr = get_counter st.code label in
      if !trace_enabled && addr = trace_target then
        Printf.eprintf "TRACE: ADR %s = %s -> %d at PC %d\n"
          (Register.to_string rd) label addr st.counter;
      set st.registers rd addr;
      { st with counter = st.counter + 4 }

  | MOVR (rd, rs) ->
      let value = get st.registers rs in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: MOVR %s = %s (%d) at PC %d\n"
          (Register.to_string rd) (Register.to_string rs) value st.counter;
      if !trace_enabled && Register.to_int rd = 6 && value = trace_x6_value then
        Printf.eprintf "TRACE X6: MOVR X6 = %s (%d) at PC %d\n"
          (Register.to_string rs) value st.counter;
      if !trace_enabled && Register.to_int rd = 2 && value = trace_x2_value then
        Printf.eprintf "TRACE X2: MOVR X2 = %s (%d) at PC %d\n"
          (Register.to_string rs) value st.counter;
      if !trace_enabled && Register.to_int rd = 8 && value = trace_x8_value then
        Printf.eprintf "TRACE X8: MOVR X8 = %s (%d) at PC %d\n"
          (Register.to_string rs) value st.counter;
      (* Trace X10 and X12 specifically for exchange debugging *)
      if !trace_enabled && (Register.to_int rd = 10 || Register.to_int rd = 12) then
        Printf.eprintf "TRACE EXCHANGE: MOVR X%d = X%d (%d) at PC %d\n"
          (Register.to_int rd) (Register.to_int rs) value st.counter;
      set st.registers rd value;
      { st with counter = st.counter + 4 }

  | MOVI (rd, imm) ->
      let value = Int64.to_int imm in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: MOVI %s = %d at PC %d\n"
          (Register.to_string rd) value st.counter;
      (* Trace X10 and X12 specifically for exchange debugging *)
      if !trace_enabled && (Register.to_int rd = 10 || Register.to_int rd = 12) then
        Printf.eprintf "TRACE EXCHANGE: MOVI X%d = %d at PC %d\n"
          (Register.to_int rd) value st.counter;
      set st.registers rd value;
      { st with counter = st.counter + 4 }

  | LDR (rt, rn, offset) ->
      let addr = get st.registers rn + offset in
      let value = read st !mem_ref addr in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: LDR %s, [%s + %d] = %d from addr %d at PC %d\n"
          (Register.to_string rt) (Register.to_string rn) offset value addr st.counter;
      if !trace_enabled && Register.to_int rt = 6 && value = trace_x6_value then
        Printf.eprintf "TRACE X6: LDR X6, [%s + %d] = %d from addr %d at PC %d\n"
          (Register.to_string rn) offset value addr st.counter;
      if !trace_enabled && Register.to_int rt = 2 && value = trace_x2_value then
        Printf.eprintf "TRACE X2: LDR X2, [%s + %d] = %d from addr %d at PC %d\n"
          (Register.to_string rn) offset value addr st.counter;
      if !trace_enabled && Register.to_int rt = 8 && value = trace_x8_value then
        Printf.eprintf "TRACE X8: LDR X8, [%s + %d] = %d from addr %d at PC %d\n"
          (Register.to_string rn) offset value addr st.counter;
      (* Trace X10 and X12 specifically for exchange debugging *)
      if !trace_enabled && (Register.to_int rt = 10 || Register.to_int rt = 12) then
        Printf.eprintf "TRACE EXCHANGE: LDR X%d, [X%d + %d] = %d from addr %d at PC %d\n"
          (Register.to_int rt) (Register.to_int rn) offset value addr st.counter;
      set st.registers rt value;
      { st with counter = st.counter + 4 }

  | STR (rs, rn, offset) ->
      let addr = get st.registers rn + offset in
      let value = get st.registers rs in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: STR %s = %d to addr %d at PC %d\n"
          (Register.to_string rs) value addr st.counter;
      if !trace_enabled && offset = 8 && value <> 0 && value <> 4 && value <> -1 then
        Printf.eprintf "TRACE data_tag: STR offset 8, addr %d gets value %d at PC %d\n"
          addr value st.counter;
      write st mem_ref addr value;
      { st with counter = st.counter + 4; memory = !mem_ref }

  (* Bytes are only those of the runtime: a block is made of words *)
  | LDRB (rt, rn, offset) ->
      let addr = get st.registers rn + offset in
      if addr < runtime_base then failwith "a byte read from the blocks";
      set st.registers rt (read_byte st.runtime addr);
      { st with counter = st.counter + 4 }

  | STRB (rs, rn, offset) ->
      let addr = get st.registers rn + offset in
      if addr < runtime_base then failwith "a byte written to the blocks";
      write_byte st.runtime addr (get st.registers rs);
      { st with counter = st.counter + 4 }
  
  | CMPR (rs1, rs2) ->
      let comparee1 = get st.registers rs1 in
      let comparee2 = get st.registers rs2 in
      let result = comparee1 - comparee2 in
      let sign1 = comparee1 < 0 in
      let sign_result = result < 0 in
      { st with 
        counter = st.counter + 4
      (* The subtraction overflows if the signs differ and the sign changes *)
      ; o_flag = sign1 <> (comparee2 < 0) && sign1 <> sign_result
      ; s_flag = sign_result
      ; z_flag = result = 0
      }
  
  | CMPI (rs, imm) ->
      let comparee = get st.registers rs in
      let result = comparee - imm in
      let sign_cmp = comparee < 0 in
      let sign_result = result < 0 in
      { st with 
        counter = st.counter + 4
      ; o_flag = sign_cmp <> (imm < 0) && sign_cmp <> sign_result
      ; s_flag = sign_result
      ; z_flag = result = 0
      }

  | CSETEQ rd ->
      set st.registers rd (if st.z_flag then 1 else 0);
      { st with counter = st.counter + 4 }

  | CSETLT rd ->
      set st.registers rd (if st.o_flag <> st.s_flag then 1 else 0);
      { st with counter = st.counter + 4 }
  
  | BEQ label ->
      if st.z_flag 
      then { st with counter = get_counter st.code label }
      else { st with counter = st.counter + 4 }

  | BNE label ->
      if not st.z_flag
      then { st with counter = get_counter st.code label }
      else { st with counter = st.counter + 4 }
  
  | BLT label ->
      if st.o_flag <> st.s_flag
      then { st with counter = get_counter st.code label }
      else { st with counter = st.counter + 4 }

  | BGE label ->
      if st.o_flag = st.s_flag
      then { st with counter = get_counter st.code label }
      else { st with counter = st.counter + 4 }

  | CALL (name, args, res, _) ->
      set st.registers res
        (call_runtime st.runtime name (List.map (get st.registers) args));
      { st with counter = st.counter + 4 }
  
  | LAB _ -> failwith "jumped between instructions (label)"

(** Create initial state from code *)
let initial (code: code) : state =
  let regs = Array.make 31 0 in
  (* x0 = heap pointer, x1 = free list pointer 
    Each block needs 144 bytes (18 words × 8 bytes each):
    - offset 0: ref_count/next_element
    - offset 8: code_pointer (for int consumers)
    - offsets 16-143: 8 fields × 2 words × 8 bytes
    We need multiple blocks, so space them 144 bytes apart. *)
  let block_size = 144 in
  regs.(0) <- 64;                    (* heap starts at first block *)
  regs.(1) <- 64 + block_size;       (* free list starts at second block *)
  { code; counter = 0
  ; registers = regs
  ; memory = Array.make (64 + 10 * block_size) 0
  ; runtime =
      { next = runtime_base; live = []; contents = Hashtbl.create 16
      ; output = Buffer.create 16 }
  ; o_flag = false; s_flag = false; z_flag = false
  }

(** Run until counter returns to 0 (cleanup jumped to lab0) *)
let run ?(max_steps=10000) (st: state) : int array =
  let mem_ref = ref st.memory in
  let step_count = ref 0 in
  let rec loop st steps =
    if steps >= max_steps then 
      failwith (Printf.sprintf "Max steps (%d) exceeded at counter %d" max_steps st.counter);
    incr step_count;
    let st' = step st mem_ref !step_count in
    if st'.counter = 0 then st'.registers
    else loop st' (steps + 1)
  in
  loop st 0

(** Run with trace output for debugging *)
let trace ?(max_steps=1000) (st: state) : unit =
  let mem_ref = ref st.memory in
  let print_regs regs =
    Printf.printf "[";
    Array.iteri (fun i v -> 
      if i > 0 then Printf.printf ", ";
      Printf.printf "%d" v
    ) regs;
    Printf.printf "]\n"
  in
  let rec loop st steps =
    if steps >= max_steps then begin
      Printf.printf "Max steps (%d) exceeded at counter %d\n" max_steps st.counter;
      Printf.printf "Registers: ";
      print_regs st.registers
    end else begin
      let st' = step st mem_ref steps in
      if st'.counter = 0 then begin
        Printf.printf "Final: ";
        print_regs st'.registers
      end else begin
        Printf.printf "%d: " st'.counter;
        print_regs st'.registers;
        Printf.printf "  %s\n" (Code.emit (fetch_at st'.code st'.counter));
        loop st' (steps + 1)
      end
    end
  in
  loop st 0

(** Run and return the value in register X1 (return2), and what was written
    to the outputs. Whatever the runtime handed out has to be given back by
    then. *)
let run_and_get_result ?(max_steps=10000) (code: code) : int * string =
  let st = initial code in
  let final_regs = run ~max_steps st in
  if st.runtime.live <> [] then
    failwith (Printf.sprintf "%d allocations were not released"
      (List.length st.runtime.live));
  (final_regs.(Register.to_int Register.return2),
   Buffer.contents st.runtime.output)