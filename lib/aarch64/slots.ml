(**
  module: Aarch64.Slots
  description: Gives the places for values beyond the registers their words.

  The code generator has a place for every value of a context, as many
  as it asks for. The first places are registers. The others are words
  above sp (Register.is_slot), in an area that the entries of the
  program make: Code.setup and Code.thread. Compiled code leaves by jumps
  alone, so sp stands still and the words of one definition are those of
  the next: a jump passes its arguments by place, in a register or in a
  word.

  Here an instruction that names a word reads it into a scratch register
  first, and writes it from one after. A load and a store leave the
  flags alone, so they can come between a comparison and its branch. A
  call of C keeps its places as they are: Code.emit_call and the machine
  read and write the words.
*)

open Code

let sp = Register.sp

(* An instruction reaches 4095 words from sp. The pushes around a call
  of C and the word behind the area (Code.thread) are within that too. *)
let most = 4000

(** The code has a word further from sp than an instruction reaches: so
    many values at once is what fits *)
exception Too_many of int

(** The offset of a word from sp *)
let word (r: Register.t) : int =
  let k = Register.slot r in
  if k >= most then raise (Too_many (most / 3 + Register.places / 2));
  Offset.address k

(** The instruction with r applied to the float registers that it reads
    and w to the one that it writes *)
let float_renamed (r: Register.t -> Register.t) (w: Register.t -> Register.t)
    : instruction -> instruction = function
    FMOVR (d, n) -> FMOVR (w d, r n)
  | FADD (d, n, m) -> FADD (w d, r n, r m)
  | FSUB (d, n, m) -> FSUB (w d, r n, r m)
  | FMUL (d, n, m) -> FMUL (w d, r n, r m)
  | FDIV (d, n, m) -> FDIV (w d, r n, r m)
  | FCMP (n, m) -> FCMP (r n, r m)
  | LDRD (d, base, offset) -> LDRD (w d, base, offset)
  | STRD (d, base, offset) -> STRD (r d, base, offset)
  | FMOVXD (x, n) -> FMOVXD (x, r n)
  | FCVTZS (x, n) -> FCVTZS (x, r n)
  | FMOVDX (d, x) -> FMOVDX (w d, x)
  | SCVTF (d, x) -> SCVTF (w d, x)
  | i -> i

(** The words among the registers, each once, with the scratch register
    that stands for it *)
let stand_ins (scratch: Register.t * Register.t) (rs: Register.t list)
    : (Register.t * Register.t) list =
  match List.sort_uniq compare (List.filter Register.is_slot rs) with
    [] -> []
  | [a] -> [(a, fst scratch)]
  | [a; b] -> [(a, fst scratch); (b, snd scratch)]
  | _ -> failwith "an instruction reads more than two words"

(** The instruction on registers alone, between the loads of the words
    that it reads and the store of the one that it writes *)
let lower (i: instruction) : code =
  let (s1, s2) = Register.scratch in
  let (f1, _) = Register.float_scratch in
  let slot = Register.is_slot in
  match i with
    (MOVR (d, s) | PUT (d, s)) when slot d || slot s ->
      if Register.equal d s then []
      else if not (slot s) then STR (s, sp, word d) :: []
      else if not (slot d) then LDR (d, sp, word s) :: []
      else LDR (s1, sp, word s) :: STR (s1, sp, word d) :: []
  | FMOVR (d, s) when slot d || slot s ->
      if Register.equal d s then []
      else if not (slot s) then STRD (s, sp, word d) :: []
      else if not (slot d) then LDRD (d, sp, word s) :: []
      else LDRD (f1, sp, word s) :: STRD (f1, sp, word d) :: []
  (* d = a - n * m, in two steps: three words are one too many to read *)
  | MSUB (d, n, m, a)
    when List.length (List.sort_uniq compare (List.filter slot [n; m; a])) > 2 ->
      LDR (s1, sp, word n) :: LDR (s2, sp, word m) :: MUL (s1, s1, s2) ::
      LDR (s2, sp, word a) :: SUB (s1, s2, s1) ::
      (if slot d then STR (s1, sp, word d) else MOVR (d, s1)) :: []
  | CALL (_, args, result, _) ->
      (* Its words are checked here, and read and written by the call *)
      List.iter (function X r | D r -> if slot r then ignore (word r))
        (result :: args);
      i :: []
  | _ ->
      let ints = stand_ins Register.scratch (Late_moves.reads i) in
      let floats =
        stand_ins Register.float_scratch (Late_moves.float_reads i) in
      let read table r = Option.value (List.assoc_opt r table) ~default:r in
      let written scratch d = if slot d then scratch else d in
      let on_registers =
        float_renamed (read floats) (written f1)
          (Late_moves.renamed (read ints) (written s1) i) in
      let stored (d: Register.t option) (store: Register.t -> instruction) =
        match d with Some d when slot d -> store d :: [] | _ -> [] in
      List.map (fun (r, s) -> LDR (s, sp, word r)) ints @
      List.map (fun (r, s) -> LDRD (s, sp, word r)) floats @
      on_registers ::
      stored (Late_moves.writes i) (fun d -> STR (s1, sp, word d)) @
      stored (Late_moves.float_writes i) (fun d -> STRD (f1, sp, word d))

(** code with every word read and written by loads and stores *)
let run (code: code) : code = List.concat_map lower code
