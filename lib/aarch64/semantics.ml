(**
  module Aarch64.Semantics
  description: Abstract machine semantics for a subset of AARCH64.
*)

open Code
open Stdint

(** An open file: what it holds, and from where it is read. One that is
    written is written at its end, and is not read. *)
type stream = { file: Buffer.t; mutable position: int option }

(** What the runtime of the driver has handed out. Its addresses are far
    above the blocks, and an access there has to be inside a live allocation. *)
type runtime =
  { mutable next: int                (* Address of the next allocation *)
  ; mutable live: (int * int) list   (* Address and words of each live one *)
  ; contents: (int, int) Hashtbl.t   (* The bytes that were written, by address *)
  ; output: Buffer.t                 (* What was written to the outputs *)
  ; files: (string, Buffer.t) Hashtbl.t  (* What each file holds, by name *)
  ; mutable streams: (int * stream) list  (* The open files, by address *)
  ; arguments: string array          (* Those of the program, its name first *)
  (* The blocks of each job of Par, by its number *)
  ; arenas: (int, int64 array ref) Hashtbl.t
  ; mutable steps: int               (* How many the jobs may still take *)
  (* The jobs of Par that wait, the oldest first: block, code, argument *)
  ; mutable jobs: (int64 * int64 * int) list
  }

let runtime_base = 1 lsl 40

(* The blocks of the jobs are between those of the program and the
  runtime: each job has that many addresses *)
let arena_base = 1 lsl 32
let arena_span = 1 lsl 28

(* Where the function of a job comes back to: no instruction is there *)
let thread_end = -4

(** Machine state *)
type state =
  { code: code               (* The program *)
  ; counter: int             (* Program counter *)
  ; registers: int64 array   (* The integer registers, and sp as the last *)
  ; floats: int64 array      (* 32 float registers, as the bits they hold *)
  ; memory: int64 array      (* Memory as growable array *)
  ; runtime: runtime         (* The allocations of the runtime *)
  ; o_flag: bool             (* Overflow flag *)
  ; s_flag: bool             (* Sign flag *)
  ; z_flag: bool             (* Zero flag *)
  }

(** Get register value *)
let get (regs: int64 array) (r: Register.t) : int64 =
  regs.(Register.to_int r)

(** Set register value *)
let set (regs: int64 array) (r: Register.t) (v: int64) : unit =
  regs.(Register.to_int r) <- v

(** The address that a register holds *)
let address (regs: int64 array) (r: Register.t) : int =
  Int64.to_int (get regs r)

let bits (x: float) : int64 = Stdlib.Int64.bits_of_float x

(** The float that a float register holds *)
let float_of (regs: int64 array) (r: Register.t) : float =
  Stdlib.Int64.float_of_bits (get regs r)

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
  if label = "thread_end" then thread_end else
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
let load (mem: int64 array) (addr: int) : int64 =
  if addr < 0 || addr >= Array.length mem then 0L
  else mem.(addr)

(** Store to memory at address (grows memory if needed) *)
let store (mem: int64 array ref) (addr: int) (value: int64) : unit =
  if addr < 0 then failwith "negative memory address"
  else if addr >= Array.length !mem then begin
    let new_size = max (addr + 1) (2 * Array.length !mem) in
    let new_mem = Array.make new_size 0L in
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

(** A word of an allocation of the runtime: eight bytes, the lowest first *)
let runtime_word (rt: runtime) (addr: int) : int64 =
  allocated rt addr 8;
  List.fold_left (fun word i ->
    Int64.logor (Int64.shift_left word 8)
      (Int64.of_int (read_byte rt (addr + i)))
  ) 0L [7; 6; 5; 4; 3; 2; 1; 0]

let set_runtime_word (rt: runtime) (addr: int) (value: int64) : unit =
  allocated rt addr 8;
  List.iter (fun i ->
    write_byte rt (addr + i) (Int64.to_int (Int64.shift_right value (8 * i)))
  ) [0; 1; 2; 3; 4; 5; 6; 7]

(** The memory of the thread that has the address among its blocks, and
    where the address is in it *)
let arena (rt: runtime) (addr: int) : int64 array ref * int =
  match Hashtbl.find_opt rt.arenas ((addr - arena_base) / arena_span) with
    Some mem -> (mem, (addr - arena_base) mod arena_span)
  | None -> failwith "access outside of the blocks of the threads"

(** Load from the blocks or from an allocation of the runtime *)
let read (st: state) (mem: int64 array) (addr: int) : int64 =
  if addr >= runtime_base then runtime_word st.runtime addr
  else if addr >= arena_base then begin
    let (mem, at) = arena st.runtime addr in
    load !mem at
  end else load mem addr

(** Store to the blocks or to an allocation of the runtime *)
let write (st: state) (mem: int64 array ref) (addr: int) (value: int64) : unit =
  if addr >= runtime_base then set_runtime_word st.runtime addr value
  else if addr >= arena_base then begin
    let (mem, at) = arena st.runtime addr in
    store mem at value
  end else store mem addr value

(** The bytes from an address of the runtime up to a 0 byte *)
let c_string (rt: runtime) (addr: int) : string =
  let bytes = Buffer.create 16 in
  let rec go addr =
    match read_byte rt addr with
      0 -> Buffer.contents bytes
    | byte -> Buffer.add_char bytes (Char.chr byte); go (addr + 1)
  in
  go addr

(** What a C function does with its int and its float arguments: those of
    the driver, write to one of the two outputs, files (they are kept in
    memory, one without a name cannot be opened, and only one that the
    program wrote can be read), and some of the math library. A float
    result is given as its bits. *)
let call_runtime (rt: runtime) (name: string) (ints: int64 list)
    (floats: float list) : int64 =
  let math =
    [("sqrt", sqrt); ("exp", exp); ("log", log); ("sin", sin); ("cos", cos)] in
  let stream address =
    match List.assoc_opt address rt.streams with
      Some file -> file
    | None -> failwith (name ^ " of a file that is not open")
  in
  match List.map Int64.to_int ints, floats with
    [words], [] when name = Runtime.alloc ->
      if words < 0 then failwith "negative size of an allocation";
      let start = rt.next in
      (* One word apart, so that the word after an allocation is not one *)
      rt.next <- start + 8 * (words + 1);
      rt.live <- (start, words) :: rt.live;
      Int64.of_int start
  | [addr], [] when name = Runtime.free ->
      if not (List.mem_assoc addr rt.live) then
        failwith "release of an address that is not allocated";
      rt.live <- List.remove_assoc addr rt.live;
      0L
  | [code], [] when name = Runtime.abort ->
      failwith (Printf.sprintf "aborted with code %d" code)
  (* The copy is for another thread: here all jobs run in one *)
  | [_; _], [] when name = Runtime.own -> 0L
  (* The jobs of Par wait in one queue, and run when Par.run is called:
    see step. A cell has its state in its first word (0 empty, 1 a job
    waits, 2 full) and what goes on with the value in its third and
    fourth: see the driver. *)
  | [p], [] when name = Runtime.par_fork ->
      rt.jobs <- rt.jobs @ [(runtime_word rt p, runtime_word rt (p + 8), p)];
      0L
  | [cell], [] when name = Runtime.par_full ->
      if runtime_word rt cell = 2L then 1L else 0L
  | [cell], [] when name = Runtime.par_wait ->
      if runtime_word rt cell = 0L then begin
        set_runtime_word rt cell 1L;
        1L
      end else 0L
  | [cell], [] when name = Runtime.par_put ->
      let waited_for = runtime_word rt cell = 1L in
      set_runtime_word rt cell 2L;
      if waited_for then
        rt.jobs <- rt.jobs @
          [(runtime_word rt (cell + 16), runtime_word rt (cell + 24), cell)];
      0L
  | [], [] when name = "seq_argc" ->
      Int64.of_int (Array.length rt.arguments)
  | [i], [] when name = "seq_argv_size" ->
      if i < 0 || i >= Array.length rt.arguments then -1L
      else Int64.of_int (String.length rt.arguments.(i))
  | [i; addr], [] when name = "seq_argv_copy" ->
      if i >= 0 && i < Array.length rt.arguments then
        String.iteri (fun at byte ->
          write_byte rt (addr + at) (Char.code byte)) rt.arguments.(i);
      0L
  | [fd; addr; bytes], [] when name = "write" ->
      if fd <> 1 && fd <> 2 then
        failwith (Printf.sprintf "write to file descriptor %d" fd);
      if bytes < 0 then failwith "write of a negative number of bytes";
      for i = 0 to bytes - 1 do
        Buffer.add_char rt.output (Char.chr (read_byte rt (addr + i)))
      done;
      Int64.of_int bytes
  | [path; mode], [] when name = "fopen" ->
      let path = c_string rt path in
      let held = Hashtbl.find_opt rt.files path in
      let fresh () = Buffer.create 16 in
      let opened = match c_string rt mode, held with
          "w", _ -> Some { file = fresh (); position = None }
        | "a", _ ->
            Some { file = Option.value held ~default:(fresh ())
                 ; position = None }
        | "r", Some file -> Some { file; position = Some 0 }
        | "r", None -> None
        | mode, _ -> failwith ("fopen with mode " ^ mode)
      in
      (match opened with
        Some opened when path <> "" ->
          Hashtbl.replace rt.files path opened.file;
          (* An address that is no allocation: only the calls here take it *)
          let address = rt.next in
          rt.next <- address + 8;
          rt.streams <- (address, opened) :: rt.streams;
          Int64.of_int address
      | _ -> 0L)
  | [addr; size; count; address], [] when name = "fwrite" ->
      let opened = stream address in
      if size < 0 || count < 0 then
        failwith "fwrite of a negative number of bytes";
      if opened.position <> None then 0L
      else begin
        for i = 0 to size * count - 1 do
          Buffer.add_char opened.file (Char.chr (read_byte rt (addr + i)))
        done;
        Int64.of_int count
      end
  | [addr; size; count; address], [] when name = "fread" ->
      let opened = stream address in
      if size < 0 || count < 0 then
        failwith "fread of a negative number of bytes";
      (match opened.position with
        Some from when size > 0 ->
          let count = min count ((Buffer.length opened.file - from) / size) in
          for i = 0 to size * count - 1 do
            write_byte rt (addr + i)
              (Char.code (Buffer.nth opened.file (from + i)))
          done;
          opened.position <- Some (from + size * count);
          Int64.of_int count
      | _ -> 0L)
  | [address], [] when name = "ftell" ->
      let opened = stream address in
      Int64.of_int
        (Option.value opened.position ~default:(Buffer.length opened.file))
  (* From the start, from where it is read, or from the end *)
  | [address; offset; from], [] when name = "fseek" ->
      let opened = stream address in
      let length = Buffer.length opened.file in
      let here = Option.value opened.position ~default:length in
      let target = offset +
        (match from with
          0 -> 0 | 1 -> here | 2 -> length
        | _ -> failwith "fseek from an unknown place") in
      if target < 0 || target > length then -1L
      else if opened.position = None && target <> length then
        failwith "fseek in a file that is written"
      else begin
        if opened.position <> None then opened.position <- Some target;
        0L
      end
  | [address], [] when name = "fclose" ->
      ignore (stream address);
      rt.streams <- List.remove_assoc address rt.streams;
      0L
  (* All bytes are read before one is written: the two may overlap *)
  | [target; source; bytes], [] when name = "memmove" ->
      if bytes < 0 then failwith "memmove of a negative number of bytes";
      List.iteri (fun i byte -> write_byte rt (target + i) byte)
        (List.init bytes (fun i -> read_byte rt (source + i)));
      Int64.of_int target
  (* An int of C: the upper half of the register is not its sign *)
  | [left; right; bytes], [] when name = "memcmp" ->
      if bytes < 0 then failwith "memcmp of a negative number of bytes";
      let rec differ i =
        if i = bytes then 0
        else
          let d = read_byte rt (left + i) - read_byte rt (right + i) in
          if d <> 0 then d else differ (i + 1)
      in
      Int64.of_int (differ 0 land 0xFFFFFFFF)
  | [], [x] when List.mem_assoc name math -> bits ((List.assoc name math) x)
  | [], [x; y] when name = "pow" -> bits (x ** y)
  | _ when List.mem name
      ([Runtime.alloc; Runtime.free; Runtime.abort; Runtime.own;
        Runtime.par_run;
        Runtime.par_fork; Runtime.par_full; Runtime.par_wait;
        Runtime.par_put; "write"; "pow";
        "fopen"; "fwrite"; "fread"; "ftell"; "fseek"; "fclose"; "memmove";
        "memcmp"; "seq_argc"; "seq_argv_size"; "seq_argv_copy"]
       @ List.map fst math) ->
      failwith (Printf.sprintf "%s called with %d ints and %d floats" name
        (List.length ints) (List.length floats))
  | _ -> failwith ("unknown C function: " ^ name)


(* Trace mode - disabled *)
let trace_enabled = ref false
let trace_target = 6625L
let trace_x6_value = 3L
let trace_x2_value = 3L
let trace_x8_value = 3L

(** The address of a place for values that is a word: see Slots *)
let word (st: state) (r: Register.t) : int =
  address st.registers Register.sp + Offset.address (Register.slot r)

(** What a call of C finds at a place, a register of these or a word *)
let at_place (st: state) (mem: int64 array ref) (regs: int64 array)
    (r: Register.t) : int64 =
  if Register.is_slot r then read st !mem (word st r) else get regs r

let set_place (st: state) (mem: int64 array ref) (regs: int64 array)
    (r: Register.t) (value: int64) : unit =
  if Register.is_slot r then write st mem (word st r) value
  else set regs r value

(** The words of an entry of the program: an area of its own among those
    of the jobs, with sp at its start *)
let new_words (rt: runtime) (registers: int64 array) : unit =
  let number = Hashtbl.length rt.arenas in
  Hashtbl.replace rt.arenas number (ref (Array.make 64 0L));
  set registers Register.sp (Int64.of_int (arena_base + number * arena_span))

(** Execute one instruction, return new state *)
let rec step (st: state) (mem_ref: int64 array ref) (step_count: int) : state =
  let instr = fetch_at_debug st.code st.counter in
  (* Trace when the target value appears *)
  let trace_check () =
    if !trace_enabled then begin
      for i = 0 to 15 do
        if st.registers.(i) = trace_target then
          Printf.eprintf "TRACE[%d]: X%d = %Ld at PC %d\n" step_count i trace_target st.counter
      done
    end
  in
  trace_check ();
  match instr with
  | ADD (rd, rs1, rs2) ->
      let r1 = get st.registers rs1 in
      let r2 = get st.registers rs2 in
      let result = Int64.add r1 r2 in
      if !trace_enabled && result = trace_target then
        Printf.eprintf "TRACE: ADD %s = %Ld + %Ld = %Ld at PC %d\n"
          (Register.to_string rd) r1 r2 result st.counter;
      set st.registers rd result;
      { st with counter = st.counter + 4 }

  | ADDSL (rd, rs1, rs2, shift) ->
      set st.registers rd
        (Int64.add (get st.registers rs1)
           (Int64.shift_left (get st.registers rs2) shift));
      { st with counter = st.counter + 4 }
  
  | ADDI (rd, rs1, imm) ->
      let r1 = get st.registers rs1 in
      let result = Int64.add r1 (Int64.of_int imm) in
      if !trace_enabled && result = trace_target then
        Printf.eprintf "TRACE: ADDI %s = %Ld + %d = %Ld at PC %d\n"
          (Register.to_string rd) r1 imm result st.counter;
      set st.registers rd result;
      { st with counter = st.counter + 4 }

  | SUB (rd, rs1, rs2) ->
      set st.registers rd (Int64.sub (get st.registers rs1) (get st.registers rs2));
      { st with counter = st.counter + 4 }
  
  | SUBI (rd, rs1, imm) ->
      let r1 = get st.registers rs1 in
      let result = Int64.sub r1 (Int64.of_int imm) in
      if !trace_enabled && result = trace_target then
        Printf.eprintf "TRACE: SUBI %s = %Ld - %d = %Ld at PC %d\n"
          (Register.to_string rd) r1 imm result st.counter;
      set st.registers rd result;
      { st with counter = st.counter + 4 }
  
  | MUL (rd, rs1, rs2) ->
      set st.registers rd (Int64.mul (get st.registers rs1) (get st.registers rs2));
      { st with counter = st.counter + 4 }
  
  | SDIV (rd, rs1, rs2) ->
      set st.registers rd (Int64.div (get st.registers rs1) (get st.registers rs2));
      { st with counter = st.counter + 4 }
  
  | MSUB (rd, rs1, rs2, rs3) ->
      (* rd = rs3 - rs1 * rs2 *)
      set st.registers rd
        (Int64.sub (get st.registers rs3)
           (Int64.mul (get st.registers rs1) (get st.registers rs2)));
      { st with counter = st.counter + 4 }

  | AND (rd, rs1, rs2) ->
      set st.registers rd (Int64.logand (get st.registers rs1) (get st.registers rs2));
      { st with counter = st.counter + 4 }

  | ORR (rd, rs1, rs2) ->
      set st.registers rd (Int64.logor (get st.registers rs1) (get st.registers rs2));
      { st with counter = st.counter + 4 }

  | EORI (rd, rs, imm) ->
      set st.registers rd (Int64.logxor (get st.registers rs) (Int64.of_int imm));
      { st with counter = st.counter + 4 }
  
  | B label ->
      { st with counter = get_counter st.code label }
  
  | BR r ->
      let target = address st.registers r in
      if target mod 4 <> 0 then begin
        Printf.eprintf "\nDEBUG BR failure:\n";
        Printf.eprintf "  PC=%d, target=%d from %s\n" st.counter target (Register.to_string r);
        Printf.eprintf "  Registers:\n";
        for i = 0 to 15 do
          Printf.eprintf "    X%d=%Ld" i st.registers.(i);
          if i mod 4 = 3 then Printf.eprintf "\n"
        done;
        (* Check memory around the bad target value *)
        let target_block = (target / 64) * 64 in
        Printf.eprintf "  Memory around target %d (block %d):\n" target target_block;
        for b = max 0 (target_block - 128) to min (Array.length st.memory - 64) (target_block + 128) do
          if b mod 64 = 0 && b + 64 <= Array.length st.memory then begin
            Printf.eprintf "    [%d]: " b;
            for i = 0 to 7 do
              Printf.eprintf "%Ld " st.memory.(b + i * 8)
            done;
            Printf.eprintf "\n"
          end
        done;
        (* Check memory around X3, X4 *)
        Printf.eprintf "  Memory around X3=%Ld X4=%Ld:\n" st.registers.(3) st.registers.(4);
        List.iter (fun addr ->
          let base = (addr / 64) * 64 in
          if base >= 0 && base + 64 <= Array.length st.memory then begin
            Printf.eprintf "    [%d]: " base;
            for i = 0 to 7 do
              Printf.eprintf "%Ld " st.memory.(base + i * 8)
            done;
            Printf.eprintf "\n"
          end
        ) [Int64.to_int st.registers.(3); Int64.to_int st.registers.(4)];
        failwith (Printf.sprintf "BR %s: unaligned jump to %d (from PC %d)" 
          (Register.to_string r) target st.counter)
      end;
      { st with counter = target }

  | ADR (rd, label) ->
      let addr = Int64.of_int (get_counter st.code label) in
      if !trace_enabled && addr = trace_target then
        Printf.eprintf "TRACE: ADR %s = %s -> %Ld at PC %d\n"
          (Register.to_string rd) label addr st.counter;
      set st.registers rd addr;
      { st with counter = st.counter + 4 }

  | MOVR (rd, rs) ->
      let value = get st.registers rs in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: MOVR %s = %s (%Ld) at PC %d\n"
          (Register.to_string rd) (Register.to_string rs) value st.counter;
      if !trace_enabled && Register.to_int rd = 6 && value = trace_x6_value then
        Printf.eprintf "TRACE X6: MOVR X6 = %s (%Ld) at PC %d\n"
          (Register.to_string rs) value st.counter;
      if !trace_enabled && Register.to_int rd = 2 && value = trace_x2_value then
        Printf.eprintf "TRACE X2: MOVR X2 = %s (%Ld) at PC %d\n"
          (Register.to_string rs) value st.counter;
      if !trace_enabled && Register.to_int rd = 8 && value = trace_x8_value then
        Printf.eprintf "TRACE X8: MOVR X8 = %s (%Ld) at PC %d\n"
          (Register.to_string rs) value st.counter;
      (* Trace X10 and X12 specifically for exchange debugging *)
      if !trace_enabled && (Register.to_int rd = 10 || Register.to_int rd = 12) then
        Printf.eprintf "TRACE EXCHANGE: MOVR X%d = X%d (%Ld) at PC %d\n"
          (Register.to_int rd) (Register.to_int rs) value st.counter;
      set st.registers rd value;
      { st with counter = st.counter + 4 }

  | PUT (rd, rs) ->
      set st.registers rd (get st.registers rs);
      { st with counter = st.counter + 4 }

  | MOVI (rd, imm) ->
      let value = imm in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: MOVI %s = %Ld at PC %d\n"
          (Register.to_string rd) value st.counter;
      (* Trace X10 and X12 specifically for exchange debugging *)
      if !trace_enabled && (Register.to_int rd = 10 || Register.to_int rd = 12) then
        Printf.eprintf "TRACE EXCHANGE: MOVI X%d = %Ld at PC %d\n"
          (Register.to_int rd) value st.counter;
      set st.registers rd value;
      { st with counter = st.counter + 4 }

  | LDR (rt, rn, offset) ->
      let addr = address st.registers rn + offset in
      let value = read st !mem_ref addr in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: LDR %s, [%s + %d] = %Ld from addr %d at PC %d\n"
          (Register.to_string rt) (Register.to_string rn) offset value addr st.counter;
      if !trace_enabled && Register.to_int rt = 6 && value = trace_x6_value then
        Printf.eprintf "TRACE X6: LDR X6, [%s + %d] = %Ld from addr %d at PC %d\n"
          (Register.to_string rn) offset value addr st.counter;
      if !trace_enabled && Register.to_int rt = 2 && value = trace_x2_value then
        Printf.eprintf "TRACE X2: LDR X2, [%s + %d] = %Ld from addr %d at PC %d\n"
          (Register.to_string rn) offset value addr st.counter;
      if !trace_enabled && Register.to_int rt = 8 && value = trace_x8_value then
        Printf.eprintf "TRACE X8: LDR X8, [%s + %d] = %Ld from addr %d at PC %d\n"
          (Register.to_string rn) offset value addr st.counter;
      (* Trace X10 and X12 specifically for exchange debugging *)
      if !trace_enabled && (Register.to_int rt = 10 || Register.to_int rt = 12) then
        Printf.eprintf "TRACE EXCHANGE: LDR X%d, [X%d + %d] = %Ld from addr %d at PC %d\n"
          (Register.to_int rt) (Register.to_int rn) offset value addr st.counter;
      set st.registers rt value;
      { st with counter = st.counter + 4 }

  | STR (rs, rn, offset) ->
      let addr = address st.registers rn + offset in
      let value = get st.registers rs in
      if !trace_enabled && value = trace_target then
        Printf.eprintf "TRACE: STR %s = %Ld to addr %d at PC %d\n"
          (Register.to_string rs) value addr st.counter;
      if !trace_enabled && offset = 8 && value <> 0L && value <> 4L && value <> -1L then
        Printf.eprintf "TRACE data_tag: STR offset 8, addr %d gets value %Ld at PC %d\n"
          addr value st.counter;
      write st mem_ref addr value;
      { st with counter = st.counter + 4; memory = !mem_ref }

  | STRZ (rn, offset) ->
      write st mem_ref (address st.registers rn + offset) 0L;
      { st with counter = st.counter + 4; memory = !mem_ref }

  (* Bytes are only those of the runtime: a block is made of words *)
  | LDRB (rt, rn, offset) ->
      let addr = address st.registers rn + offset in
      if addr < runtime_base then failwith "a byte read from the blocks";
      set st.registers rt (Int64.of_int (read_byte st.runtime addr));
      { st with counter = st.counter + 4 }

  | STRB (rs, rn, offset) ->
      let addr = address st.registers rn + offset in
      if addr < runtime_base then failwith "a byte written to the blocks";
      write_byte st.runtime addr (address st.registers rs);
      { st with counter = st.counter + 4 }

  | FMOVR (rd, rn) ->
      set st.floats rd (get st.floats rn);
      { st with counter = st.counter + 4 }

  | FADD (rd, rn, rm) ->
      set st.floats rd (bits (float_of st.floats rn +. float_of st.floats rm));
      { st with counter = st.counter + 4 }

  | FSUB (rd, rn, rm) ->
      set st.floats rd (bits (float_of st.floats rn -. float_of st.floats rm));
      { st with counter = st.counter + 4 }

  | FMUL (rd, rn, rm) ->
      set st.floats rd (bits (float_of st.floats rn *. float_of st.floats rm));
      { st with counter = st.counter + 4 }

  | FDIV (rd, rn, rm) ->
      set st.floats rd (bits (float_of st.floats rn /. float_of st.floats rm));
      { st with counter = st.counter + 4 }

  (* With a NaN the overflow flag is set, and neither of the other two *)
  | FCMP (rn, rm) ->
      let a = float_of st.floats rn in
      let b = float_of st.floats rm in
      { st with
        counter = st.counter + 4
      ; o_flag = Float.is_nan a || Float.is_nan b
      ; s_flag = a < b
      ; z_flag = a = b
      }

  | CSETMI rd ->
      set st.registers rd (if st.s_flag then 1L else 0L);
      { st with counter = st.counter + 4 }

  | LDRD (rt, rn, offset) ->
      set st.floats rt (read st !mem_ref (address st.registers rn + offset));
      { st with counter = st.counter + 4 }

  | STRD (rs, rn, offset) ->
      write st mem_ref (address st.registers rn + offset) (get st.floats rs);
      { st with counter = st.counter + 4; memory = !mem_ref }

  | FMOVXD (rd, rn) ->
      set st.registers rd (get st.floats rn);
      { st with counter = st.counter + 4 }

  | FMOVDX (rd, rn) ->
      set st.floats rd (get st.registers rn);
      { st with counter = st.counter + 4 }

  | SCVTF (rd, rn) ->
      set st.floats rd (bits (Stdlib.Int64.to_float (get st.registers rn)));
      { st with counter = st.counter + 4 }

  (* A NaN is 0, and what is too large is the largest int *)
  | FCVTZS (rd, rn) ->
      let x = float_of st.floats rn in
      set st.registers rd
        (if Float.is_nan x then 0L
         else if x >= 9.2233720368547758e18 then Stdlib.Int64.max_int
         else if x <= -9.2233720368547758e18 then Stdlib.Int64.min_int
         else Stdlib.Int64.of_float x);
      { st with counter = st.counter + 4 }
  
  | CMPR (rs1, rs2) ->
      let comparee1 = get st.registers rs1 in
      let comparee2 = get st.registers rs2 in
      let negative n = Int64.compare n 0L < 0 in
      let result = Int64.sub comparee1 comparee2 in
      let sign1 = negative comparee1 in
      let sign_result = negative result in
      { st with 
        counter = st.counter + 4
      (* The subtraction overflows if the signs differ and the sign changes *)
      ; o_flag = sign1 <> negative comparee2 && sign1 <> sign_result
      ; s_flag = sign_result
      ; z_flag = Int64.compare result 0L = 0
      }
  
  | CMPI (rs, imm) ->
      let comparee = get st.registers rs in
      let negative n = Int64.compare n 0L < 0 in
      let result = Int64.sub comparee (Int64.of_int imm) in
      let sign_cmp = negative comparee in
      let sign_result = negative result in
      { st with 
        counter = st.counter + 4
      ; o_flag = sign_cmp <> (imm < 0) && sign_cmp <> sign_result
      ; s_flag = sign_result
      ; z_flag = Int64.compare result 0L = 0
      }

  | CSETEQ rd ->
      set st.registers rd (if st.z_flag then 1L else 0L);
      { st with counter = st.counter + 4 }

  | CSETLT rd ->
      set st.registers rd (if st.o_flag <> st.s_flag then 1L else 0L);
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

  | BPL label ->
      if not st.s_flag
      then { st with counter = get_counter st.code label }
      else { st with counter = st.counter + 4 }

  (* The jobs of Par run here, one after the other and the oldest first,
    until none is left: the function at the address, and those that the
    jobs make. A job that waits for a value ends; the put makes a job of
    what goes on. *)
  | CALL (name, [X p; X result], res, _) when name = Runtime.par_run ->
      let rt = st.runtime in
      let p = Int64.to_int (at_place st mem_ref st.registers p) in
      let result = Int64.to_int (at_place st mem_ref st.registers result) in
      let lists = Int64.to_int (call_runtime rt Runtime.alloc [3L] []) in
      rt.jobs <- rt.jobs @ [(read st !mem_ref p, read st !mem_ref (p + 8), p)];
      let rec work () =
        match rt.jobs with
          [] -> ()
        | (block, code, arg) :: rest ->
            rt.jobs <- rest;
            run_function st mem_ref step_count ~lists block code arg;
            work () in
      work ();
      ignore (call_runtime rt Runtime.free [Int64.of_int lists] []);
      if read st !mem_ref (result + 16) = 0L then
        failwith "a computation waits for a value that is never put";
      (match res with
        X r -> set_place st mem_ref st.registers r 0L
      | D _ -> failwith "the result of a run in a float register");
      { st with counter = st.counter + 4; memory = !mem_ref }

  | CALL (name, args, res, _) ->
      let ints = List.filter_map (function
          X r -> Some (at_place st mem_ref st.registers r)
        | D _ -> None) args in
      let floats = List.filter_map (function
          D r ->
            Some (Stdlib.Int64.float_of_bits (at_place st mem_ref st.floats r))
        | X _ -> None) args in
      let result = call_runtime st.runtime name ints floats in
      (match res with
        X r -> set_place st mem_ref st.registers r result
      | D r -> set_place st mem_ref st.floats r result);
      { st with counter = st.counter + 4; memory = !mem_ref }
  
  | LAB _ -> failwith "jumped between instructions (label)"
  | LIVE _ -> failwith "a marker of live registers in code that runs"

  (* The driver has no blocks here: the memory is taken *)
  | MORE ->
      set st.registers Register.free
        (Int64.add (get st.registers Register.heap)
          (Int64.of_int (Offset.field1 Offset.fields_per_block)));
      set st.registers Register.closures 0L;
      { st with counter = st.counter + 4 }

(** A function of type int -o int runs to its end on its argument, as the
    driver enters a job: from the label thread, with registers of its
    own, and with lists of blocks at the address that are new: one block
    and the memory after it, which was never used. It has its own words
    for values as well. *)
and run_function (st: state) (mem_ref: int64 array ref) (step_count: int)
    ~(lists: int) (block: int64) (code: int64) (arg: int) : unit =
  let rt = st.runtime in
  let number = Hashtbl.length rt.arenas in
  Hashtbl.replace rt.arenas number (ref (Array.make 1024 0L));
  let blocks = arena_base + number * arena_span in
  write st mem_ref lists (Int64.of_int blocks);
  write st mem_ref (lists + 8)
    (Int64.of_int (blocks + Offset.field1 Offset.fields_per_block));
  write st mem_ref (lists + 16) 0L;
  let registers = Array.make 32 0L in
  registers.(0) <- Int64.of_int lists;
  registers.(1) <- block;
  registers.(2) <- code;
  registers.(3) <- Int64.of_int arg;
  new_words rt registers;
  let rec run (job: state) : unit =
    if job.counter <> thread_end then begin
      if rt.steps <= 0 then failwith "Max steps exceeded in a job";
      rt.steps <- rt.steps - 1;
      run (step job mem_ref step_count)
    end in
  run { st with counter = get_counter st.code "thread"; registers
      ; floats = Array.make 32 0L
      ; o_flag = false; s_flag = false; z_flag = false }

(** Create initial state from code. The program is run with the arguments,
    its name first. *)
let initial ?(arguments=["program"]) (code: code) : state =
  let regs = Array.make 32 0L in
  (* x0 = heap pointer, x1 = free list pointer 
    Each block needs 144 bytes (18 words × 8 bytes each):
    - offset 0: ref_count/next_element
    - offset 8: code_pointer (for int consumers)
    - offsets 16-143: 8 fields × 2 words × 8 bytes
    We need multiple blocks, so space them 144 bytes apart. *)
  let block_size = 144 in
  regs.(0) <- 64L;                   (* heap starts at first block *)
  regs.(1) <- Int64.of_int (64 + block_size);  (* free list starts at second block *)
  let runtime =
    { next = runtime_base; live = []; contents = Hashtbl.create 16
    ; output = Buffer.create 16
    ; files = Hashtbl.create 4; streams = []
    ; arguments = Array.of_list arguments
    ; arenas = Hashtbl.create 4; steps = 0; jobs = [] } in
  new_words runtime regs;
  { code; counter = 0
  ; registers = regs
  ; floats = Array.make 32 0L
  ; memory = Array.make (64 + 10 * block_size) 0L
  ; runtime
  ; o_flag = false; s_flag = false; z_flag = false
  }

(** Run until counter returns to 0 (cleanup jumped to lab0) *)
let run ?(max_steps=10000) (st: state) : int64 array =
  let mem_ref = ref st.memory in
  let step_count = ref 0 in
  st.runtime.steps <- max_steps;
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
  st.runtime.steps <- max_steps;
  let print_regs regs =
    Printf.printf "[";
    Array.iteri (fun i v -> 
      if i > 0 then Printf.printf ", ";
      Printf.printf "%Ld" v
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

(** Run and return the value in register X1 (return2), what was written to
    the outputs, and what each file holds, by name. Whatever the runtime
    handed out has to be given back by then, and every file closed. *)
let run_and_get_result ?(max_steps=10000) ?arguments (code: code)
    : int * string * (string * string) list =
  let st = initial ?arguments code in
  let final_regs = run ~max_steps st in
  if st.runtime.live <> [] then
    failwith (Printf.sprintf "%d allocations were not released"
      (List.length st.runtime.live));
  if st.runtime.streams <> [] then
    failwith (Printf.sprintf "%d files were not closed"
      (List.length st.runtime.streams));
  (Int64.to_int final_regs.(Register.to_int Register.return2),
   Buffer.contents st.runtime.output,
   List.sort compare (Hashtbl.fold (fun name file files ->
     (name, Buffer.contents file) :: files) st.runtime.files []))