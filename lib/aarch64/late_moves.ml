(**
  module: Aarch64.Late_moves
  description: Makes the moves between registers as late as possible.

  The code generator puts the values where each command wants them, so a
  value is often moved again before anything has read it. Here a move only
  notes which register has the value. What follows reads it there, and a
  move is made where the register matters: before a jump out of the code,
  before a call of C, and at a label that is entered from elsewhere. A
  chain of moves becomes one move, and a move of a register to itself
  none.

  The code names registers as before: a name stands for the value that
  the code as written would have there. `places` says where each is.

  A name can be a word of memory as well (Register.is_slot): a place for
  a value beyond the registers. Its value is in a register while one is
  free, and goes to the word where the word matters. Where no register
  is free, a value waits in a word beside: one that the code does not
  name, since a word that it names may hold a float, and floats are not
  followed here.
*)

open Code

(** No place is left to move through, or two paths cannot agree: the
    code is then used as it was written *)
exception Stuck of string

(* For the name of each register and word: the register or word that has
  its value, or -1 if it has none that is read *)
type places = int array

let number = Register.to_int

let is_slot (p: int) : bool = Register.is_slot (Register.mk p)

(* The lists of blocks stay where they are: the code that is not seen
  here knows them by their registers *)
let pinned (r: int) : bool =
  r = number Register.heap || r = number Register.free
  || r = number Register.closures

(* The registers that a value may be put into, the scratch one last *)
let candidates : int list =
  List.map number Register.for_values @ [number Register.temp]

let identity (names: int) : places = Array.init names Fun.id

let occupied (where: places) (p: int) : bool = Array.exists (( = ) p) where

(* The last names are words beside: no instruction of the code names them *)
let beside = 32

(** A word beside that has no value, and is none of those left out *)
let free_slot ?(but=fun _ -> false) (where: places) : int =
  let rec find p =
    if p >= Array.length where then raise (Stuck "no place is free")
    else if not (occupied where p) && not (but p) then p
    else find (p + 1) in
  find (Array.length where - beside)

(** A place that has no value: the one preferred, if it is a register for
    values; else such a register; else the one preferred, if it is a
    word; else a word beside *)
let free_register (where: places) ~(prefer: int) : int =
  if List.mem prefer candidates && not (occupied where prefer) then prefer
  else
    match List.find_opt (fun p -> not (occupied where p)) candidates with
      Some p -> p
    | None ->
        if is_slot prefer && not (occupied where prefer) then prefer
        else free_slot where

(** The integer registers that an instruction reads *)
let reads : instruction -> Register.t list = function
    ADD (_, n, m) | SUB (_, n, m) | MUL (_, n, m) | SDIV (_, n, m)
  | AND (_, n, m) | ORR (_, n, m) | ADDSL (_, n, m, _) | CMPR (n, m)
  | STR (n, m, _) | STRB (n, m, _) -> [n; m]
  | MSUB (_, n, m, a) -> [n; m; a]
  | ADDI (_, n, _) | SUBI (_, n, _) | EORI (_, n, _) | MOVR (_, n)
  | LDR (_, n, _) | LDRB (_, n, _) | LDRD (_, n, _) | STRD (_, n, _)
  | STRZ (n, _)
  | FMOVDX (_, n) | SCVTF (_, n) | CMPI (n, _) | BR n -> [n]
  | _ -> []

(** The integer register that an instruction writes *)
let writes : instruction -> Register.t option = function
    ADD (d, _, _) | SUB (d, _, _) | MUL (d, _, _) | SDIV (d, _, _)
  | AND (d, _, _) | ORR (d, _, _) | ADDSL (d, _, _, _) | MSUB (d, _, _, _)
  | ADDI (d, _, _) | SUBI (d, _, _) | EORI (d, _, _) | MOVR (d, _)
  | ADR (d, _) | MOVI (d, _) | LDR (d, _, _) | LDRB (d, _, _)
  | FMOVXD (d, _) | FCVTZS (d, _) | CSETMI d | CSETEQ d | CSETLT d -> Some d
  | _ -> None

(** The float registers that an instruction reads *)
let float_reads : instruction -> Register.t list = function
    FMOVR (_, n) | FMOVXD (_, n) | FCVTZS (_, n) | STRD (n, _, _) -> [n]
  | FADD (_, n, m) | FSUB (_, n, m) | FMUL (_, n, m) | FDIV (_, n, m)
  | FCMP (n, m) -> [n; m]
  | _ -> []

(** The float register that an instruction writes *)
let float_writes : instruction -> Register.t option = function
    FMOVR (d, _) | FADD (d, _, _) | FSUB (d, _, _) | FMUL (d, _, _)
  | FDIV (d, _, _) | LDRD (d, _, _) | FMOVDX (d, _) | SCVTF (d, _) -> Some d
  | _ -> None

(** The instruction with r applied to the integer registers that it reads
    and w to the one that it writes *)
let renamed (r: Register.t -> Register.t) (w: Register.t -> Register.t)
    : instruction -> instruction = function
    ADD (d, n, m) -> ADD (w d, r n, r m)
  | SUB (d, n, m) -> SUB (w d, r n, r m)
  | MUL (d, n, m) -> MUL (w d, r n, r m)
  | SDIV (d, n, m) -> SDIV (w d, r n, r m)
  | AND (d, n, m) -> AND (w d, r n, r m)
  | ORR (d, n, m) -> ORR (w d, r n, r m)
  | ADDSL (d, n, m, shift) -> ADDSL (w d, r n, r m, shift)
  | MSUB (d, n, m, a) -> MSUB (w d, r n, r m, r a)
  | ADDI (d, n, i) -> ADDI (w d, r n, i)
  | SUBI (d, n, i) -> SUBI (w d, r n, i)
  | EORI (d, n, i) -> EORI (w d, r n, i)
  | MOVR (d, n) -> MOVR (w d, r n)
  | ADR (d, l) -> ADR (w d, l)
  | MOVI (d, i) -> MOVI (w d, i)
  | LDR (d, n, o) -> LDR (w d, r n, o)
  | LDRB (d, n, o) -> LDRB (w d, r n, o)
  | STR (t, n, o) -> STR (r t, r n, o)
  | STRB (t, n, o) -> STRB (r t, r n, o)
  | STRZ (n, o) -> STRZ (r n, o)
  | LDRD (d, n, o) -> LDRD (d, r n, o)
  | STRD (d, n, o) -> STRD (d, r n, o)
  | FMOVXD (d, n) -> FMOVXD (w d, n)
  | FCVTZS (d, n) -> FCVTZS (w d, n)
  | FMOVDX (d, n) -> FMOVDX (d, r n)
  | SCVTF (d, n) -> SCVTF (d, r n)
  | CMPR (n, m) -> CMPR (r n, r m)
  | CMPI (n, i) -> CMPI (r n, i)
  | CSETMI d -> CSETMI (w d)
  | CSETEQ d -> CSETEQ (w d)
  | CSETLT d -> CSETLT (w d)
  | BR n -> BR (r n)
  | ( B _ | BEQ _ | BNE _ | BLT _ | BGE _ | BPL _ | LAB _ | CALL _ | LIVE _
    | PUT _ | MORE
    | FMOVR _ | FADD _ | FSUB _ | FMUL _ | FDIV _ | FCMP _ ) as i -> i

(** The moves that take every value from where it is to where it shall be,
    for the names that have a place in both. The moves happen at once in
    effect: none overwrites what another still reads. spare: registers
    that must not be moved through. *)
let moves_between ?(spare=[]) (now: places) (then_: places) : code =
  let pending = ref [] in
  Array.iteri (fun name target ->
    let source = now.(name) in
    if target >= 0 && source >= 0 && target <> source then begin
      (match List.assoc_opt target !pending with
        Some other when other <> source ->
          raise (Stuck "two values for one register")
      | _ -> ());
      if not (List.mem (target, source) !pending) then
        pending := (target, source) :: !pending
    end) then_;
  let code = ref [] in
  let move d s =
    code := MOVR (Register.mk d, Register.mk s) :: !code in
  while !pending <> [] do
    let read p = List.exists (fun (_, s) -> s = p) !pending in
    match List.find_opt (fun (d, _) -> not (read d)) !pending with
      Some (d, s) ->
        move d s;
        pending := List.filter (fun m -> m <> (d, s)) !pending
    | None ->
        (* Only rings are left: one value waits in a place beside *)
        let (_, s) = List.hd !pending in
        let usable p =
          not (occupied then_ p) && not (List.mem p spare)
          && not (List.exists (fun (d, s) -> d = p || s = p) !pending) in
        let through =
          match List.find_opt usable candidates with
            Some p -> p
          | None -> free_slot ~but:(fun p -> not (usable p)) then_ in
        move through s;
        pending := List.map (fun (d, s') ->
          (d, if s' = s then through else s')) !pending
  done;
  List.rev !code

(** code with its moves made late. entered: the labels that code which is
    not given here jumps to; so does every label whose address is taken,
    and every label that is not in the code. *)
let run ~(entered: string -> bool) (code: code) : code =
  let defined = List.filter_map (function LAB l -> Some l | _ -> None) code in
  let taken = List.filter_map (function ADR (_, l) -> Some l | _ -> None) code in
  let outside (l: string) : bool =
    entered l || List.mem l taken || not (List.mem l defined) in
  (* The names: every register, the words that the code names, as places
    of ints or of floats, and the words beside *)
  let names =
    let of_places = List.map (function X r | D r -> r) in
    let named = function
        CALL (_, args, result, live) -> of_places (result :: args @ live)
      | LIVE live -> live
      | PUT (d, s) -> [d; s]
      | i ->
          reads i @ Option.to_list (writes i)
          @ float_reads i @ Option.to_list (float_writes i) in
    List.fold_left (fun n i ->
      List.fold_left (fun n r -> max n (number r + 1)) n (named i)) 32 code
    + beside in
  let identity () = identity names in
  let out = ref [] in
  let emit (i: instruction) = out := i :: !out in
  (* Where the values are, unless the code here is not reached from above *)
  let current : places option ref = ref (Some (identity ())) in
  (* For a label inside: where the values are when it is reached *)
  let at_label : (string, places) Hashtbl.t = Hashtbl.create 16 in
  let here () : places =
    match !current with
      Some where -> where
    | None ->
        (* An entry of a table: reached by a computed jump *)
        let where = identity () in
        current := Some where;
        where in
  let go ?spare (where: places) (target: places) =
    List.iter emit (moves_between ?spare where target) in
  let at_home (where: places) : places =
    Array.mapi (fun name p -> if p >= 0 then name else -1) where in
  (* Every value into the register of its name *)
  let settle () =
    let where = here () in
    let target = at_home where in
    go where target;
    current := Some target in
  (* A register of its own for each name: another path to a label may
    have two values where this one has one *)
  let apart () =
    let where = here () in
    Array.iteri (fun name p ->
      if p >= 0 && not (pinned name) then begin
        let first = ref (-1) in
        Array.iteri (fun other q ->
          if q = p && !first < 0 then first := other) where;
        let keeper =
          if where.(p) = p && not (pinned p) then p else !first in
        if name <> keeper then begin
          where.(name) <- -1;
          let q = free_register where ~prefer:name in
          emit (MOVR (Register.mk q, Register.mk p));
          where.(name) <- q
        end
      end) where in
  (* The jump to a label, or the arrival at it from above *)
  let towards ~(leaves: bool) (l: string) =
    if outside l then settle ()
    else
      match Hashtbl.find_opt at_label l with
        None ->
          apart ();
          Hashtbl.replace at_label l (Array.copy (here ()))
      | Some target ->
          let where = here () in
          if leaves then go where target
          else begin
            (* The code below goes on with what the label does not have *)
            let wider = Array.copy target in
            Array.iteri (fun name p ->
              if p >= 0 && wider.(name) < 0 then begin
                wider.(name) <-
                  (if occupied wider p then free_register wider ~prefer:name
                   else p)
              end) where;
            go where wider;
            current := Some wider
          end in
  let read (where: places) (r: Register.t) : Register.t =
    let p = where.(number r) in
    if p >= 0 then Register.mk p else r in
  (* The register that takes what an instruction writes under a name *)
  let written (where: places) (r: Register.t) : Register.t =
    let name = number r in
    if pinned name then r
    else begin
      let p = where.(name) in
      let shared () =
        Array.exists Fun.id
          (Array.mapi (fun other q -> other <> name && q = p) where) in
      if p >= 0 && not (shared ()) && is_slot p then begin
        (* What is new goes to a register, if one is free *)
        where.(name) <- -1;
        let q = free_register where ~prefer:p in
        where.(name) <- q;
        Register.mk q
      end
      else if p >= 0 && not (shared ()) then Register.mk p
      else if p = name then begin
        (* The other names for the old value go elsewhere *)
        Array.iteri (fun other q ->
          if other <> name && q = p then begin
            where.(other) <- -1;
            let q' = free_register where ~prefer:other in
            emit (MOVR (Register.mk q', Register.mk p));
            where.(other) <- q'
          end) where;
        Register.mk p
      end else begin
        where.(name) <- -1;
        let q = free_register where ~prefer:name in
        where.(name) <- q;
        Register.mk q
      end
    end in
  List.iter (fun (i: instruction) ->
    match i with
      LAB l ->
        (match !current with
          Some _ ->
            if outside l then settle () else towards ~leaves:true l
        | None -> ());
        current := Some (
          if outside l then identity ()
          else
            match Hashtbl.find_opt at_label l with
              Some where -> Array.copy where
            | None ->
                let where = identity () in
                Hashtbl.replace at_label l (Array.copy where);
                where);
        emit i
    | B l ->
        ignore (here ());
        towards ~leaves:true l;
        emit i;
        current := None
    | BEQ l | BNE l | BLT l | BGE l | BPL l ->
        ignore (here ());
        towards ~leaves:false l;
        emit i
    | BR r ->
        let where = here () in
        let p = number (read where r) in
        (* The address is read where it is, if no value has to go there *)
        let in_the_way = where.(p) >= 0 && where.(p) <> p && not (pinned p) in
        let needed =
          Array.exists Fun.id
            (Array.mapi (fun name q -> q >= 0 && name = p && q <> p) where) in
        if in_the_way || needed || where.(number r) < 0 then begin
          settle ();
          emit i
        end else begin
          let target = at_home where in
          target.(number r) <- -1;
          go ~spare:[p] where target;
          emit (BR (Register.mk p))
        end;
        current := None
    | CALL (_, _, result, _) ->
        settle ();
        emit i;
        (match result with
          X r -> (here ()).(number r) <- number r
        | D _ -> ())
    | LIVE live ->
        let where = here () in
        Array.iteri (fun name _ ->
          if not (pinned name)
             && not (List.exists (fun r -> number r = name) live)
          then where.(name) <- -1) where
    | PUT (d, s) ->
        let where = here () in
        let name = number d in
        let from = where.(number s) and has = where.(name) in
        let alone =
          not (Array.exists Fun.id (Array.mapi (fun other q ->
            other <> name && q = has) where)) in
        (* What the other path writes under the name goes here too *)
        let into =
          if has >= 0 then (if alone && not (pinned has) then has else -1)
          else if occupied where name then -1
          else name in
        if from >= 0 && into >= 0 && into <> from then begin
          emit (MOVR (Register.mk into, Register.mk from));
          where.(name) <- into
        end else where.(name) <- from
    | MOVR (d, s) when number d = number s -> ignore (here ())
    | MOVR (d, s) when not (pinned (number d)) && not (pinned (number s)) ->
        let where = here () in
        where.(number d) <- where.(number s)
    | _ ->
        let where = here () in
        let sources = List.map (fun r -> (number r, read where r)) (reads i) in
        let from r = List.assoc (number r) sources in
        let target = Option.map (written where) (writes i) in
        emit (renamed from (fun r -> Option.value target ~default:r) i)
  ) code;
  List.rev !out

(** code without its markers *)
let plain (code: code) : code =
  List.filter_map (function
      LIVE _ -> None
    | PUT (d, s) -> Some (MOVR (d, s))
    | i -> Some i) code
