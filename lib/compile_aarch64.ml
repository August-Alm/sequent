(**
  module: Compile_checked
  description: Compile checked AXIL commands to AARCH64 assembly.
  
  This compiler operates on checked_command, where each AST node carries
  its typing context. This eliminates manual context threading and the
  bugs that come with it.
*)

open Common.Identifiers
open Axil.Terms
open Axil.Checked
open Axil.Types.AxilTypes
open Axil.Types.AxilBase
open Aarch64.Code
open Aarch64.Substitution

(* ========================================================================= *)
(* State Monad: fresh labels, code that lies aside, the declarations, and   *)
(* a block that is held                                                      *)
(* ========================================================================= *)

(* What a block is for: the list that it comes from and goes back to *)
type kind = Closure | Data

(* A value that is still in its field of the held block: the variable that
  has it now, and whether it was loaded from there *)
type kept = { var: var; field: int; loaded: bool }

(* A block that waits in Register.held. kind: of the store that takes it.
  cleared: its count is 0. zero:
  the fields that have a 0 in their first word. tagged: the constructor
  whose tag it has. join: a label for after the store that takes the
  block: see code_entry. *)
type held =
  { kind: kind; kept: kept list; cleared: bool; zero: int list
  ; tagged: Path.t option; join: string option }

(* The matches that the root of an alloc can come to: every match, or
  these *)
type roots = { anywhere: bool; matches: checked_command list }

type progress =
  { next_label: int
  ; aside: code list   (* The latest first *)
  ; decs: dec Path.tbl
  ; roots: roots
  (* For each type with closures: the index of its direct method *)
  ; direct: (Path.t * int) list
  ; held: held option
  (* The code is made up to the next store of data, and goes to this
    label after it *)
  ; until: string option
  (* A copy that was made without a count: the next match only reads it *)
  ; lent: var option
  (* The program starts threads: see Reference Counting *)
  ; atomic: bool
  }

type 'a state = progress -> 'a * progress

let return (x: 'a) : 'a state = fun s -> (x, s)
let bind (m: 'a state) (f: 'a -> 'b state) : 'b state =
  fun s -> let (a, s') = m s in f a s'
let ( let* ) = bind

let run_state (m: 'a state) (label: int) (decs: dec Path.tbl) (roots: roots)
    (direct: (Path.t * int) list) (atomic: bool) : 'a =
  let (a, s) =
    m { next_label = label; aside = []; decs; roots; direct; held = None
      ; until = None; lent = None; atomic }
  in
  if s.aside <> [] then failwith "code left aside at the end" else a

let fresh_label : int state =
  fun s -> (s.next_label, { s with next_label = s.next_label + 1 })

let atomic : bool state = fun s -> (s.atomic, s)

let declarations : dec Path.tbl state = fun s -> (s.decs, s)

(** The index of the method that the code of a closure of this type begins
    with: see direct_methods *)
let direct_method (dec: dec) : int state =
  fun s ->
    match List.find_opt (fun (name, _) -> Path.equal name dec.name) s.direct
    with
      Some (_, idx) -> (idx, s)
    | None -> failwith "a closure of a type that the program has none of"

(** Whether the root of an alloc can come to this match: see root_matches *)
let meets_root (cmd: checked_command) : bool state =
  fun s -> (s.roots.anywhere || List.memq cmd s.roots.matches, s)

let hold (held: held) : unit state =
  fun s -> ((), { s with held = Some held })

(** The held block of the kind, if one is held: this takes it *)
let take_held (kind: kind) : held option state =
  fun s ->
    match s.held with
      Some held when held.kind = kind -> (Some held, { s with held = None })
    | _ -> (None, s)

let nothing_held : unit state =
  fun s ->
    if s.held = None then ((), s) else failwith "a held block was not taken"

(** The label for after the store that takes the held block of data, and
    the constructor whose tag the block has *)
let held_data : (string option * Path.t option) state =
  fun s ->
    match s.held with
      Some { kind = Data; join; tagged; _ } -> ((join, tagged), s)
    | _ -> ((None, None), s)

(** The code that m makes, which has to end at the next store of data: it
    goes to the label from there *)
let until (l: string) (m: 'a state) : 'a state =
  fun s ->
    if s.held <> None || s.lent <> None || s.until <> None then
      failwith "code is made twice where a block is held or a copy lent";
    let (a, s') = m { s with until = Some l } in
    if s'.until <> None then failwith "no store ends the code made twice";
    if s'.lent <> None then failwith "the code made twice lends a copy";
    (a, s')

(** At a store of data: the label to go to after it, if the code ends
    here *)
let ends_here : string option state =
  fun s -> (s.until, { s with until = None })

let lend (v: var) : unit state =
  fun s ->
    if s.lent <> None then failwith "two values are lent at once";
    ((), { s with lent = Some v })

(** Whether the value that a match takes is the one lent: this ends it *)
let take_lent (v: var) : bool state =
  fun s ->
    match s.lent with
      Some x when Ident.equal x v -> (true, { s with lent = None })
    | _ -> (false, s)

let nothing_lent : unit state =
  fun s ->
    if s.lent = None then ((), s) else failwith "a lent value was not matched"

(** At a substitute, given as (target, source): the lent value goes on
    under the name of its target *)
let substitute_lent (mapping: (var * var) list) : unit state =
  fun s ->
    match s.lent with
      None -> ((), s)
    | Some x ->
        (match List.filter (fun (_, src) -> Ident.equal src x) mapping with
          [(tgt, _)] -> ((), { s with lent = Some tgt })
        | _ -> failwith "a lent value is copied or dropped")

(** The kept values after a substitute, given as (target, source): each
    goes on under the name of its target. One that is copied or dropped
    is read for that: it has to be loaded. *)
let moved (mapping: (var * var) list) (kept: kept list) : kept list =
  List.concat_map (fun c ->
    match List.filter (fun (_, src) -> Ident.equal src c.var) mapping with
      [(tgt, _)] -> [{ c with var = tgt }]
    | copies ->
        List.map (fun (tgt, _) -> { c with var = tgt; loaded = true }) copies
  ) kept

(** At a substitute: the kept values follow it. The variables whose values
    were not loaded: their registers hold nothing to move. *)
let substitute_held (mapping: (var * var) list) : var list state =
  fun s ->
    match s.held with
      None -> ([], s)
    | Some held ->
        let after = moved mapping held.kept in
        let unloaded = List.filter (fun c -> not c.loaded) in
        if List.length (unloaded after) <> List.length (unloaded held.kept)
        then failwith "a value that was not loaded is used";
        (List.map (fun c -> c.var) (unloaded held.kept),
         { s with held = Some { held with kept = after } })

(** Whether the Axil check has as linear what the declaration makes, a
    value (producer) or a closure: then no block of it is ever shared or
    dropped. always: see Axil.Terms.dec_linear. *)
let linear ?always (dec: dec) ~(producer: bool) : bool state =
  fun s -> (dec_linear ?always s.decs dec ~producer, s)

(** Code for a path that is seldom taken, with its own label and its own
    jump back. It is put after the next jump that ends a command: so the
    common path has no taken branch, and the other one has two. *)
let aside (code: code) : unit state =
  fun s -> ((), { s with aside = code :: s.aside })

(* The latest first: a path that branches to another one put aside comes
  later than that one, and Late_moves wants to see the branch first *)
let take_aside : code state =
  fun s -> (List.concat s.aside, { s with aside = [] })

(** The code of a command, followed by what was put aside meanwhile *)
let with_aside (code: code) : code state =
  let* aside = take_aside in
  if aside = [] then return code
  else
    match List.find_opt (function LAB _ -> false | _ -> true) (List.rev code) with
      Some (B _ | BR _) -> return (code @ aside)
    | _ -> failwith "code put aside after a command that does not end with a jump"

(* ========================================================================= *)
(* Context and Register Mapping                                              *)
(* ========================================================================= *)

(** Position of a variable from the END of the context (0 = last element). *)
let position_from_end (ctx: ctx) (x: var) : int =
  let rec find_pos lst i =
    match lst with
      [] -> failwith ("variable not found in context: " ^ Ident.name x)
    | (v, _) :: rest ->
        if Ident.equal v x then i
        else find_pos rest (i + 1)
  in
  let pos_from_start = find_pos ctx 0 in
  let len = List.length ctx in
  len - 1 - pos_from_start

(** Maps variable to its first register (block pointer).  *)
let symbol_location1 (ctx: ctx) (x: var) : Register.t =
  let pos = position_from_end ctx x in
  Register.location (2 * pos)

(** Maps variable to its second register (value/tag). *)
let symbol_location2 (ctx: ctx) (x: var) : Register.t =
  let pos = position_from_end ctx x in
  Register.location (2 * pos + 1)

(** Register for a fresh binding (after all existing vars). *)
let fresh_location1 (ctx: ctx) : Register.t =
  Register.location (2 * List.length ctx)

let fresh_location2 (ctx: ctx) : Register.t =
  Register.location (2 * List.length ctx + 1)

(** Check if type is external (primitive) PRODUCER.
    Only external PRODUCERS use one register (just the value in location2).
    External CONSUMERS (Cns (Ext _)) use two registers like regular codata:
    - location1 = block pointer (captured environment)
    - location2 = code address
    This unifies CNewInt with CNew and CAxiom with CInvoke. *)
let is_ext_type (ct: chiral_typ) : bool =
  match ct with Prd (Ext _) -> true | _ -> false

(** A float is in the float register of its position, not in location2 *)
let is_float_type (ct: chiral_typ) : bool =
  match ct with Prd (Ext Float) -> true | _ -> false

let symbol_float (ctx: ctx) (x: var) : Register.t =
  Register.float_location (position_from_end ctx x)

(** Where the value of a variable of an external type is *)
let symbol_place (ctx: ctx) (x: var) : place =
  match List.find_opt (fun (v, _) -> Ident.equal v x) ctx with
    Some (_, ct) when is_float_type ct -> D (symbol_float ctx x)
  | _ -> X (symbol_location2 ctx x)

(** The registers that hold something at a context: those of the heap, two
    for each variable, and the float register of each float *)
let registers_in_use (ctx: ctx) : place list =
  X Register.heap :: X Register.free :: X Register.closures ::
  List.init (2 * List.length ctx) (fun n -> X (Register.location n)) @
  List.filter_map (fun (x, ct) ->
    if is_float_type ct then Some (D (symbol_float ctx x)) else None) ctx

(** The integer registers that hold a value of a context: one for an int,
    none for a float, none for the variables left out *)
let live ?(without=[]) (ctx: ctx) : Register.t list =
  List.concat_map (fun (x, ct) ->
    if is_float_type ct || List.exists (Ident.equal x) without then []
    else if is_ext_type ct then [symbol_location2 ctx x]
    else [symbol_location1 ctx x; symbol_location2 ctx x]) ctx

(** For Late_moves: what holds a value where a command begins. A held
    block does; a kept value that was not loaded has no register. *)
let live_at (ctx: ctx) : instruction state =
  fun s ->
    match s.held with
      None -> (LIVE (live ctx), s)
    | Some { kept; _ } ->
        let without = List.filter_map (fun c ->
          if c.loaded then None else Some c.var) kept in
        (LIVE (Register.held :: live ~without ctx), s)

(* ========================================================================= *)
(* Control Flow Helpers                                                      *)
(* ========================================================================= *)

let skip_if_zero (this: Register.t) (code: code) : code state =
  let* lab = fresh_label in
  let label = "lab" ^ string_of_int lab in
  return (
    CMPI (this, 0) ::
    BEQ label ::
    code @
    LAB label :: [])

(* ========================================================================= *)
(* Reference Counting                                                        *)
(* ========================================================================= *)
(* The count of a block is the number of names it has beyond the first.
  In a program that starts threads, other threads may have names of a
  block whose count is not 0, and change the count: it gains and loses in
  one step, see Code.LDADD. A count of 0 stays 0 until the one name there
  is makes another, so it is read as any word, and so is the block. A name
  that gives a block up where the count was not 0 may find that it was the
  last one after all.
  A program without threads has the count in the scratch register after
  the test, and writes it back. *)

(** The count of the block gains k, in one step. The scratch register is
    left with what the count was. *)
let add_count (this: Register.t) (k: int) : code =
  MOVI (Register.temp, Int64.of_int k) ::
  LDADD (Register.temp, Register.temp, this) :: []

(** Where the scratch register has the count: one less *)
let one_less (this: Register.t) : code =
  SUBI (Register.temp, Register.temp, 1) ::
  STR (Register.temp, this, Offset.reference_count) :: []

let share_block_n (this: Register.t) (k: int) : code state =
  let* atomic = atomic in
  skip_if_zero this (
    if atomic then add_count this k
    else
      LDR (Register.temp, this, Offset.reference_count) ::
      ADDI (Register.temp, Register.temp, k) ::
      STR (Register.temp, this, Offset.reference_count) :: [])

let share_block (this: Register.t) : code state =
  share_block_n this 1

let label (n: int) : string = "lab" ^ string_of_int n

(** Drops a reference: a block that is not shared goes to the blocks to
    erase. The path for a shared one lies aside: there the block goes to
    them too if the reference was the last one after all. *)
let erase_block (this: Register.t) : code state =
  let* shared_lab = fresh_label in
  let* back_lab = fresh_label in
  let* atomic = atomic in
  let* () = aside (
    LAB (label shared_lab) ::
    (if atomic then
      add_count this (-1) @
      CMPI (Register.temp, 0) ::
      BNE (label back_lab) ::
      STR (Register.free, this, Offset.next_element) ::
      MOVR (Register.free, this) :: []
    else one_less this) @
    B (label back_lab) :: []) in
  return (
    CMPI (this, 0) ::
    BEQ (label back_lab) ::
    LDR (Register.temp, this, Offset.reference_count) ::
    CMPI (Register.temp, 0) ::
    BNE (label shared_lab) ::
    STR (Register.free, this, Offset.next_element) ::
    MOVR (Register.free, this) ::
    LAB (label back_lab) :: [])

let rec share_fields (accu: Register.t) (this: Register.t) (fields: int list)
    : code state =
  match fields with
    [] -> return []
  | k :: rest ->
      let* share_code = share_block accu in
      let* rest = share_fields accu this rest in
      return (
        LDR (accu, this, Offset.field1 k) ::
        share_code @
        rest)

let rec erase_fields (accu: Register.t) (this: Register.t) (n: int) : code state =
  if n = 0 then return []
  else
    let* erase_code = erase_block accu in
    let* rest = erase_fields accu this (n - 1) in
    return (
      LDR (accu, this, Offset.field1 (n - 1)) ::
      erase_code @
      rest)

(** For the list that has run out, and no closure gave a block back: a
    block that is to be erased, or memory never used. Every path ends with
    a jump to back_lab. *)
let from_free (accu: Register.t) (back_lab: string) : code state =
  let* erase_code = erase_fields accu Register.heap Offset.fields_per_block in
  let* erase_lab = fresh_label in
  return (
    MOVR (Register.heap, Register.free) ::
    LDR (Register.free, Register.free, Offset.next_element) ::
    CMPI (Register.free, 0) ::
    BNE (label erase_lab) ::
    ADDI (Register.free, Register.heap, Offset.field1 Offset.fields_per_block) ::
    B back_lab ::
    LAB (label erase_lab) ::
    STRZ (Register.heap, Offset.next_element) ::
    erase_code @
    B back_lab :: [])

(** The next block of the list. The path for a list that has run out lies
    aside: what closures gave back comes first.
    unread: nobody reads the count of the block, and it is not cleared *)
let acquire_block ?(unread=false) (accu: Register.t) (this: Register.t)
    : code state =
  let* refill_lab = fresh_label in
  let* back_lab = fresh_label in
  let* from_free_code = from_free accu (label back_lab) in
  let* () = aside (
    LAB (label refill_lab) ::
    MOVR (Register.heap, Register.closures) ::
    MOVI (Register.closures, 0L) ::
    CMPI (Register.heap, 0) ::
    BNE (label back_lab) ::
    from_free_code) in
  return (
    MOVR (this, Register.heap) ::
    LDR (Register.heap, Register.heap, Offset.next_element) ::
    (if unread then [] else STRZ (this, Offset.reference_count) :: []) @
    CMPI (Register.heap, 0) ::
    BEQ (label refill_lab) ::
    LAB (label back_lab) :: [])

(** With threads, on the path of a block that has other names, after what
    it holds was shared: the loads from the block, and then its count goes
    down. In that order: once the count is down, a thread that has the
    last name
    may use the block for something else. If this name was the last one
    after all, the block goes to the blocks to erase, where what it holds
    loses the counts again that it just got.
    The last load may be the one into the register of the block: its
    value waits in the float scratch register meanwhile. *)
let drop_after (this: Register.t) (loads: code) : code state =
  let* fine_lab = fresh_label in
  let drop =
    add_count this (-1) @
    CMPI (Register.temp, 0) ::
    BNE (label fine_lab) ::
    STR (Register.free, this, Offset.next_element) ::
    MOVR (Register.free, this) ::
    LAB (label fine_lab) :: [] in
  let overwrites = function
      LDR (target, _, _) -> Register.equal target this | _ -> false in
  match List.rev loads with
    LDR (target, from, offset) :: before
    when Register.equal target this && Register.equal from this ->
      if List.exists overwrites before then
        failwith "a block is read after its register is overwritten";
      return (
        List.rev before @
        LDR (Register.temp, this, offset) ::
        FMOVDX (Register.float_temp, Register.temp) ::
        drop @
        FMOVXD (this, Register.float_temp) :: [])
  | _ ->
      if List.exists overwrites loads then
        failwith "a block is read after its register is overwritten";
      return (loads @ drop)

(* Lazy GC: children get erased at acquire time when block is recycled.
  A closure's block goes to a list of its own, so that data takes the
  blocks of data again in the order they were given back: a structure built
  and read in one order then stays in that order in memory.
  fields: those that can hold a block. The first word of any other field
  is 0. The path for a shared block lies aside; with threads it has the
  loads too: see drop_after.
  loads: what is read from the block then, on either path.
  unique: the block is known not to be shared, and nothing is tested. *)
let release_block ?(closure=false) ?(unique=false)
    (accu: Register.t) (this: Register.t) (fields: int list) (loads: code)
    : code state =
  let list = if closure then Register.closures else Register.heap in
  (* The block is free, and its children have moved out *)
  let give_back =
    STR (list, this, Offset.next_element) ::
    MOVR (list, this) :: [] in
  if unique then return (give_back @ loads)
  else
  let* atomic = atomic in
  let* share_code = share_fields accu this fields in
  let* shared_lab = fresh_label in
  let* back_lab = fresh_label in
  let test =
    LDR (Register.temp, this, Offset.reference_count) ::
    CMPI (Register.temp, 0) ::
    BNE (label shared_lab) :: [] in
  if atomic then
    let* drop = drop_after this loads in
    let* () = aside (
      LAB (label shared_lab) ::
      share_code @
      drop @
      B (label back_lab) :: []) in
    return (test @ give_back @ loads @ LAB (label back_lab) :: [])
  else
    let* () = aside (
      LAB (label shared_lab) ::
      one_less this @
      share_code @
      B (label back_lab) :: []) in
    return (test @ give_back @ LAB (label back_lab) :: loads)

(* ========================================================================= *)
(* Store/Load Operations                                                     *)
(* ========================================================================= *)

(** Store a single value into a block.
    src_ctx is the context where v's registers can be looked up.
    
    MOVE SEMANTICS: No share before storing.
    Ownership MOVES from register to block field.
    If a value needs to survive in both places, linearization must
    contract it first (create a copy via Substitute).
    unread: see store
    zero: the fields that have a 0 in their first word already *)
let store_value ?(unread=false) ?(zero=[]) (v: var) (ct: chiral_typ)
    (src_ctx: ctx) (into: Register.t) (k: int) : code state =
  let no_block =
    if unread || List.mem k zero then []
    else STRZ (into, Offset.field1 k) :: [] in
  if is_float_type ct then
    return (
      STRD (symbol_float src_ctx v, into, Offset.field2 k) ::
      no_block)
  else if is_ext_type ct then
    return (
      STR (symbol_location2 src_ctx v, into, Offset.field2 k) ::
      no_block)
  else
    (* Move semantics: just store, no share *)
    return (
      STR (symbol_location2 src_ctx v, into, Offset.field2 k) ::
      STR (symbol_location1 src_ctx v, into, Offset.field1 k) :: [])

(** Load a binder from a block.
    x_ctx is the context where x is at the head (x :: as). *)
let load_binder
    (x: var) (ct: chiral_typ) (x_ctx: ctx) (from: Register.t) (k: int) : code =
  let is_ext = is_ext_type ct in
  if is_float_type ct then
    LDRD (symbol_float x_ctx x, from, Offset.field2 k) :: []
  else if is_ext then
    LDR (symbol_location2 x_ctx x, from, Offset.field2 k) :: []
  else
    LDR (symbol_location2 x_ctx x, from, Offset.field2 k) ::
    LDR (symbol_location1 x_ctx x, from, Offset.field1 k) :: []

let store_block (ctx: ctx) (into: Register.t) (k: int) : code =
  STR (fresh_location1 ctx, into, Offset.field1 k) :: []

let load_block (ctx: ctx) (from: Register.t) (k: int) : code =
  LDR (fresh_location1 ctx, from, Offset.field1 k) :: []

(** For the fields below k, which hold no value: 0 in the first word, the
    only one that erase and share read. zero: see store_value *)
let rec store_zeroes ?(zero=[]) (into: Register.t) (k: int) : code =
  if k = 0 then []
  else
    (if List.mem (k - 1) zero then []
     else STRZ (into, Offset.field1 (k - 1)) :: []) @
    store_zeroes ~zero into (k - 1)

(** Store multiple values into a block.
    vs: values to store (in order)
    as_ctx: tail context (after vs)
    unread: see store
    kept: the values that are in their fields already
    zero: see store_value *)
let rec store_values ?(unread=false) ?(kept=[]) ?zero (vs: ctx)
    (as_ctx: ctx) (into: Register.t) (k: int) : code state =
  match vs with
    [] -> return (if unread then [] else store_zeroes ?zero into k)
  | _ when k = 0 -> return []
  | (v, ct) :: rest_vs ->
      let v_ctx = vs @ as_ctx in
      let stays =
        List.exists (fun c -> Ident.equal c.var v && c.field = k - 1) kept in
      let* this_store =
        if stays then return []
        else store_value ~unread ?zero v ct v_ctx into (k - 1) in
      let* rest_store =
        store_values ~unread ~kept ?zero rest_vs as_ctx into (k - 1) in
      return (this_store @ rest_store)

(** Load multiple binders from a block.
    xs: binders to load (in order)
    as_ctx: tail context (after xs)
    After load, the full context is: xs @ as_ctx
    skip: the fields that are not loaded *)
let rec load_binders ?(skip=[]) (xs: ctx) (as_ctx: ctx) (from: Register.t)
    (k: int) : code =
  match xs with
    [] -> []
  | _ when k = 0 -> []
  | (x, ct) :: rest_xs ->
      let x_ctx = xs @ as_ctx in
      (if List.mem (k - 1) skip then []
       else load_binder x ct x_ctx from (k - 1)) @
      load_binders ~skip rest_xs as_ctx from (k - 1)

(** Helper to split list into chunks *)
let take n lst = 
  let rec aux n acc lst =
    if n = 0 then List.rev acc
    else match lst with
        [] -> List.rev acc
      | x :: xs -> aux (n - 1) (x :: acc) xs
  in aux n [] lst

let drop n lst =
  let rec aux n lst =
    if n = 0 then lst
    else match lst with
        [] -> []
      | _ :: xs -> aux (n - 1) xs
  in aux n lst

(** Store remaining values in linked blocks. *)
let rec store_rest ?(unread=false) (vs: ctx) (as_ctx: ctx) : code state =
  match vs with
  | [] -> return []
  | _ ->
      let vars = take (Offset.fields_per_block - 1) vs in
      let rest = drop (Offset.fields_per_block - 1) vs in
      let rest_ctx = rest @ as_ctx in
      let this = fresh_location1 rest_ctx in
      let accu = fresh_location2 rest_ctx in
      let* acquire = acquire_block ~unread accu this in
      let* store_rest_code = store_rest ~unread rest as_ctx in
      (* Context for vars is vars @ rest_ctx *)
      let* stores =
        store_values ~unread vars rest_ctx Register.heap
          (Offset.fields_per_block - 1) in
      return (
        store_block (vars @ rest_ctx) Register.heap (Offset.fields_per_block - 1) @
        stores @
        acquire @
        store_rest_code)

(** Store environment: creates linked blocks for all values.
    vs: values to store
    as_ctx: tail context (context after vs)
    closure: the first block is one that a closure gave back, if there is
    one: see release_block
    unread: the blocks are never shared or dropped, so nobody reads their
    counts or the words that hold no value: those are not written
    A held block of the kind is the first block: no list is touched, and
    the values that it keeps are not stored. *)
let store ?(closure=false) ?(unread=false) (vs: ctx) (as_ctx: ctx)
    : code state =
  match vs with
  | [] ->
      return (MOVI (fresh_location1 as_ctx, 0L) :: [])
  | _ ->
      let vars = take Offset.fields_per_block vs in
      let rest = drop Offset.fields_per_block vs in
      let rest_ctx = rest @ as_ctx in
      let this = fresh_location1 rest_ctx in
      let accu = fresh_location2 rest_ctx in
      let* store_rest_code = store_rest ~unread rest as_ctx in
      let clear =
        if unread then [] else STRZ (this, Offset.reference_count) :: [] in
      let* held = take_held (if closure then Closure else Data) in
      match held with
        Some { kept; cleared; zero; join; _ } ->
          let in_place c =
            match List.nth_opt vars (Offset.fields_per_block - 1 - c.field) with
              Some (v, _) -> Ident.equal v c.var
            | None -> false in
          if List.exists (fun c -> not c.loaded && not (in_place c)) kept then
            failwith "a value that was not loaded is not kept in its field";
          let* stores =
            store_values ~unread ~kept ~zero vars rest_ctx Register.held
              Offset.fields_per_block in
          (* Where the path of a shared block joins, the block is where
            that path has it: see Code.PUT *)
          return (
            stores @
            (if join = None then MOVR (this, Register.held)
             else PUT (this, Register.held)) ::
            (if cleared then [] else clear) @
            store_rest_code)
      | None when not closure ->
        (* Context for vars is vars @ rest_ctx = vs @ as_ctx *)
        let* stores =
          store_values ~unread vars rest_ctx Register.heap
            Offset.fields_per_block in
        let* acquire = acquire_block ~unread accu this in
        return (
          stores @
          acquire @
          store_rest_code)
      | None ->
        (* A block that a closure gave back, if there is one; the path for
          one as for data lies aside *)
        let* stores =
          store_values ~unread vars rest_ctx Register.closures
            Offset.fields_per_block in
        let* others =
          store_values ~unread vars rest_ctx Register.heap
            Offset.fields_per_block in
        let* other_lab = fresh_label in
        let* back_lab = fresh_label in
        let* from_free_code = from_free accu (label back_lab) in
        let* () = aside (
          LAB (label other_lab) ::
          others @
          MOVR (this, Register.heap) ::
          LDR (Register.heap, Register.heap, Offset.next_element) ::
          clear @
          CMPI (Register.heap, 0) ::
          BNE (label back_lab) ::
          from_free_code) in
        return (
          CMPI (Register.closures, 0) ::
          BEQ (label other_lab) ::
          stores @
          MOVR (this, Register.closures) ::
          LDR (Register.closures, this, Offset.next_element) ::
          clear @
          LAB (label back_lab) ::
          store_rest_code)

(** The fields of the values that can hold a block, the first value being
    in the given field and the next ones below: a value of an external
    type has 0 in the first word of its field *)
let block_fields (vars: ctx) (first: int) : int list =
  List.concat (List.mapi (fun i (_, ct) ->
    if is_ext_type ct then [] else [first - i]) vars)

(** Load remaining values from linked blocks. *)
let rec load_rest ?(unique=false) ?(borrowed=false) (xs: ctx) (as_ctx: ctx)
    : code state =
  match xs with
  | [] -> return []
  | _ ->
      let vars = take (Offset.fields_per_block - 1) xs in
      let rest = drop (Offset.fields_per_block - 1) xs in
      let rest_ctx = rest @ as_ctx in
      let this = fresh_location1 rest_ctx in
      let accu = fresh_location2 rest_ctx in
      let* load_rest_code = load_rest ~unique ~borrowed rest as_ctx in
      let values = block_fields vars (Offset.fields_per_block - 2) in
      let loads =
        load_block (vars @ rest_ctx) this (Offset.fields_per_block - 1) @
        load_binders vars rest_ctx this (Offset.fields_per_block - 1) in
      (* The last field links the block before *)
      let* release =
        if borrowed then
          let* share = share_fields accu this values in
          return (share @ loads)
        else
          release_block ~unique accu this
            ((Offset.fields_per_block - 1) :: values) loads in
      return (
        load_rest_code @
        release)

(** Load environment: loads all values from linked blocks.
    xs: binders to load (become new prefix of context)
    as_ctx: tail context
    After load, context is xs @ as_ctx (xs at HEAD, as_ctx at TAIL).
    Used by both codeClause and codeMethod - they differ only in what xs and as_ctx are.
    closure: the first block is that of a closure: see release_block
    unique: no block of the environment is shared
    hold: the first block is not released: it waits in Register.held with
    these values, and those that are not loaded stay in their fields
    shared: with hold, for a first block that may be shared: the code that
    follows the load on the path where it is. That path lies aside: the
    block stays, and its values are shared and loaded.
    borrowed: the value stays with another name of it: no block is given
    back or tested, and what the blocks hold is shared *)
let load ?(closure=false) ?(unique=false) ?(borrowed=false)
    ?(hold: kept list option) ?(shared: code option) (xs: ctx) (as_ctx: ctx)
    : code state =
  match xs with
    [] -> return []
  | _ ->
      let vars = take Offset.fields_per_block xs in
      let rest = drop Offset.fields_per_block xs in
      let rest_ctx = rest @ as_ctx in
      let this = fresh_location1 rest_ctx in
      let accu = fresh_location2 rest_ctx in
      let* load_rest_code = load_rest ~unique ~borrowed rest as_ctx in
      let values = block_fields vars (Offset.fields_per_block - 1) in
      let skip = Option.map (List.filter_map (fun c ->
        if c.loaded then None else Some c.field)) hold in
      let loads =
        load_binders ?skip vars rest_ctx this Offset.fields_per_block in
      let* release =
        match hold, shared with
          Some _, None -> return (MOVR (Register.held, this) :: loads)
        | Some _, Some code ->
            let* atomic = atomic in
            let* share_code = share_fields accu this values in
            let all = load_binders vars rest_ctx this Offset.fields_per_block in
            let* shared_code =
              if atomic then
                let* drop = drop_after this all in
                return (share_code @ drop)
              else return (one_less this @ share_code @ all) in
            let* shared_lab = fresh_label in
            let* () = aside (
              LAB (label shared_lab) ::
              shared_code @
              code) in
            return (
              LDR (Register.temp, this, Offset.reference_count) ::
              CMPI (Register.temp, 0) ::
              BNE (label shared_lab) ::
              MOVR (Register.held, this) :: loads)
        | None, _ when borrowed ->
            let* share = share_fields accu this values in
            return (share @ loads)
        | None, _ -> release_block ~closure ~unique accu this values loads in
      return (
        load_rest_code @
        release)

(* ========================================================================= *)
(* Destinations                                                              *)
(* ========================================================================= *)
(* A destination is the address of the two words that it fills, in its
  second register. Its first register is 0, unless it is the root of an
  alloc: then it is the block, which has data_tag = indirect_tag and the
  words at field 0 until it is unfolded. *)

let indirect_tag = -1

(** 0 in the first word of these fields: of what is there, erase and share
    read that word alone, as a block *)
let clear_blocks (into: Register.t) (fields: int list) : code =
  List.map (fun k -> STRZ (into, Offset.field1 k)) fields

(** Aside: from the root of an alloc in block_reg to the value that it was
    filled with, block and second word, and on to the label [back]. Gives
    the label of that path.
    borrowed: see load; the root stays as it is. *)
let follow_root ~(borrowed: bool) (block_reg: Register.t)
    (word_reg: Register.t) (back: string) : string state =
  let* follow_lab = fresh_label in
  let* owned_lab = fresh_label in
  let lab n = "lab" ^ string_of_int n in
  let* atomic = atomic in
  (* Shared: the value it holds gains a reference, and the root loses one;
    with threads in that order, as in drop_after *)
  let* shared =
    if atomic then
      let* share = share_block word_reg in
      let* fine_lab = fresh_label in
      return (
        LDR (word_reg, block_reg, Offset.field1 0) ::
        share @
        FMOVDX (Register.float_temp, word_reg) ::
        LDR (word_reg, block_reg, Offset.field2 0) ::
        add_count block_reg (-1) @
        CMPI (Register.temp, 0) ::
        BNE (lab fine_lab) ::
        STR (Register.free, block_reg, Offset.next_element) ::
        MOVR (Register.free, block_reg) ::
        LAB (lab fine_lab) ::
        FMOVXD (block_reg, Register.float_temp) :: [])
    else
      let* share = share_block block_reg in
      return (
        one_less block_reg @
        LDR (block_reg, block_reg, Offset.field1 0) ::
        share) in
  let* () = aside (
    LAB (lab follow_lab) ::
    LDR (word_reg, block_reg, Offset.field2 0) ::
    (if borrowed then
      LDR (block_reg, block_reg, Offset.field1 0) ::
      B back :: []
    else
    LDR (Register.temp, block_reg, Offset.reference_count) ::
    CMPI (Register.temp, 0) ::
    BEQ (lab owned_lab) ::
    shared @
    B back ::
    (* Unique: the value moves out and the block is freed *)
    LAB (lab owned_lab) ::
    LDR (Register.temp, block_reg, Offset.field1 0) ::
    STR (Register.heap, block_reg, Offset.next_element) ::
    MOVR (Register.heap, block_reg) ::
    MOVR (block_reg, Register.temp) ::
    B back :: [])) in
  return (lab follow_lab)

(** Leaves the tag of the value in tag_reg and its constructor block in
    block_reg. The block of a filled root destination is followed aside.
    borrowed: see load; the root stays as it is.
    rooted: a root can come here: see root_matches *)
let load_tag ?(borrowed=false) ?(rooted=true) (block_reg: Register.t)
    (tag_reg: Register.t) : code state =
  let* loop_lab = fresh_label in
  let* done_lab = fresh_label in
  let lab n = "lab" ^ string_of_int n in
  let* look =
    if rooted then
      let* follow = follow_root ~borrowed block_reg tag_reg (lab loop_lab) in
      return (CMPI (tag_reg, indirect_tag) :: BEQ follow :: [])
    else return [] in
  return (
    LAB (lab loop_lab) ::
    CMPI (block_reg, 0) ::
    BEQ (lab done_lab) ::
    LDR (tag_reg, block_reg, Offset.data_tag) ::
    look @
    LAB (lab done_lab) :: [])

(* ========================================================================= *)
(* Thunks                                                                    *)
(* ========================================================================= *)
(* raise.thunk has one constructor and one field, a closure. The types need
  it; in memory a thunk is the two words of its closure. No block is made
  for it and its match loads nothing. The only other value of such a type
  is the root of an alloc: its second word is the mark of alloc, which no
  address of code is. *)

let is_thunk (xtor: Path.t) : bool =
  Path.equal xtor Common.Types.Prim.thunk_sym

(** The match of a thunk: its registers have what it holds, or the root of
    an alloc, which is followed aside.
    borrowed: another name of the value has its count; what it holds gets
    one of its own.
    rooted: a root can come here: see root_matches *)
let unwrap_thunk ?(borrowed=false) ?(rooted=true) (block_reg: Register.t)
    (code_reg: Register.t) : code state =
  let* share = if borrowed then share_block block_reg else return [] in
  if not rooted then return share
  else
  let* test_lab = fresh_label in
  let test = "lab" ^ string_of_int test_lab in
  let* follow = follow_root ~borrowed block_reg code_reg test in
  return (
    LAB test ::
    CMPI (code_reg, Int64.to_int Offset.alloc_sentinel) ::
    BEQ follow ::
    share)

(** The tag for the dispatch of a match. One clause needs none, unless a
    root can come to it. *)
let tag_code ?(borrowed=false) (cmd: checked_command)
    (branches: checked_branch list) (block_reg: Register.t)
    (tag_reg: Register.t) : code state =
  let* rooted = meets_root cmd in
  if not rooted && List.length branches = 1 then return []
  else load_tag ~borrowed ~rooted block_reg tag_reg

(* ========================================================================= *)
(* Branch Table Generation                                                   *)
(* ========================================================================= *)

(** One entry per index below n; [present] are the indices that have a branch.
    Another index cannot be the tag, so its entry only needs a defined label. *)
let rec code_table (n: int) (lab_base: int) (lab_branch: int) (present: int list)
    : code =
  if n = 0 then []
  else
    let base = "lab" ^ string_of_int lab_base in
    B (if List.mem lab_branch present
       then base ^ "b" ^ string_of_int lab_branch else base) ::
    code_table (n - 1) lab_base (lab_branch + 1) present

(** The indices of the branches that are present *)
let branch_indices (get_original_index: Path.t -> int)
    (branches: checked_branch list) : int list =
  List.map (fun (branch: checked_branch) -> get_original_index branch.xtor) branches

(* A match with more clauses than this jumps through a table *)
let compare_limit = 4

(** The dispatch on the tag of a match, and its clauses: each one comes
    with the index of its constructor and the number of its arguments.
    With few clauses the tag is compared. The clause of the constructor
    with the most arguments is the usual one (cons, node): it follows
    without a taken branch, and no tag is compared for it, since the value
    has no other constructor. Any other clause takes one branch. *)
let dispatch (tag_reg: Register.t) (base_lab: int)
    (clauses: (int * int * code) list) : code =
  let entry idx = label base_lab ^ "b" ^ string_of_int idx in
  let labeled (idx, _, code) = LAB (entry idx) :: code in
  let indices = List.map (fun (idx, _, _) -> idx) clauses in
  match clauses with
    first :: _ when List.length clauses <= compare_limit ->
      let (usual, _, _) as usual_clause =
        List.fold_left (fun ((_, most, _) as best) ((_, args, _) as clause) ->
          if args >= most then clause else best) first clauses in
      let others = List.filter (fun (idx, _, _) -> idx <> usual) clauses in
      List.concat_map (fun idx ->
        if idx = usual then []
        else [CMPI (tag_reg, Offset.jump_length idx); BEQ (entry idx)]) indices @
      List.concat_map labeled (usual_clause :: others)
  | _ ->
      let max_idx = List.fold_left max 0 indices in
      ADR (Register.temp, label base_lab) ::
      (if max_idx = 0 then []
       else ADD (Register.temp, Register.temp, tag_reg) :: []) @
      BR Register.temp ::
      LAB (label base_lab) ::
      (if max_idx = 0 then [] else code_table (max_idx + 1) base_lab 0 indices) @
      List.concat_map labeled clauses

(* ========================================================================= *)
(* Methods                                                                   *)
(* ========================================================================= *)
(* The code of a closure begins with one of its methods, the direct one: an
  invoke of it is one jump. Before it lies one jump for each other method,
  and an invoke of that one goes through it. The direct method is that of
  the constructor with the most arguments (cons, some), the first such one.
  A declaration at hand can lack the constructors that its type rules out,
  so the choice is made over all that the program makes or invokes. *)

(** The commands inside a command *)
let inner : checked_command -> checked_command list = function
    CLet { body; _ } | CSubstitute { body; _ } | CLit { body; _ }
  | CBinop { body; _ } | CUnop { body; _ } | CExtern { body; _ }
  | CAlloc { body; _ } | CFill { body; _ } | CUnfold { body; _ }
  | CTake { body; _ } | CPut { body; _ } -> [body]
  | CSwitch { branches; _ } ->
      List.map (fun (b: checked_branch) -> b.body) branches
  | CNew { branches; body; _ } ->
      body :: List.map (fun (b: checked_branch) -> b.body) branches
  | CNewInt { branch_body; cont_body; _ }
  | CNewDest { branch_body; cont_body; _ } -> [branch_body; cont_body]
  | CIf { then_cmd; else_cmd; _ } -> [then_cmd; else_cmd]
  | CInvoke _ | CJump _ | CAxiom _ | CAxiomDest _ | CRet _ | CEnd _ -> []

(** For each type that the program has closures of: the index of its
    direct method *)
let direct_methods (defs: checked_definition Path.tbl) : (Path.t * int) list =
  (* The best so far: (arguments, - index) *)
  let best = ref [] in
  let note (dec: dec) =
    List.iter (fun (x: xtor) ->
      let mine = (List.length x.argument_types, - x.original_index) in
      let (same, others) =
        List.partition (fun (name, _) -> Path.equal name dec.name) !best in
      if List.for_all (fun (_, other) -> mine > other) same then
        best := (dec.name, mine) :: others) dec.xtors in
  let rec walk (cmd: checked_command) =
    (match cmd with
      CNew { dec; _ } | CInvoke { dec; _ } -> note dec
    | _ -> ());
    List.iter walk (inner cmd) in
  List.iter (fun (_, (def: checked_definition)) -> walk def.body)
    (Path.to_list defs);
  List.map (fun (name, (_, negated)) -> (name, - negated)) !best

(** How many instructions before the code of a closure the jump to a method
    lies that is not the direct one *)
let method_slot ~(direct: int) (idx: int) : int =
  if idx < direct then idx + 1 else idx

(** The jumps to the methods that a closure has beside the direct one, the
    last slot first. A slot without a method is never jumped to. *)
let method_table (base_lab: int) ~(direct: int) (present: int list) : code =
  let others = List.filter (fun idx -> idx <> direct) present in
  let slots =
    List.fold_left (fun n idx -> max n (method_slot ~direct idx)) 0 others in
  List.init slots (fun i ->
    B (match List.find_opt (fun idx ->
         method_slot ~direct idx = slots - i) others with
        Some idx -> label base_lab ^ "b" ^ string_of_int idx
      | None -> label base_lab))

(* ========================================================================= *)
(* Substitution Handling                                                     *)
(* ========================================================================= *)

let occurrences (subst: (var * var) list) (src: var) : var list =
  List.filter_map (fun (tgt, s) ->
    if Ident.equal s src then Some tgt else None
  ) subst

let transpose (src_ctx: ctx) (subst: (var * var) list) 
    : (var * var list) list =
  List.map (fun (v, _) -> (v, occurrences subst v)) src_ctx

let update_reference_count (r: Register.t) (n: int) : code state =
  if n = 0 then erase_block r
  else if n = 1 then return []
  else share_block_n r (n - 1)

let rec code_weakening_contraction
    (ctx: ctx) (usage: (var * var list) list) : code state =
  match ctx, usage with
    [], [] -> return []
  | (v, ct) :: rest_ctx, (_, targets) :: rest_usage ->
      if is_ext_type ct then
        code_weakening_contraction rest_ctx rest_usage
      else
        let* update =
          update_reference_count (symbol_location1 ctx v) (List.length targets)
        in
        let* rest = code_weakening_contraction rest_ctx rest_usage in
        return (update @ rest)
  | _ -> failwith "context and usage list length mismatch"

(* The moves between the integer registers, and those between the float
  registers *)
let connections (src_ctx: ctx) (tgt_ctx: ctx) (usage: (var * var list) list)
    : Register.t list list * Register.t list list =
  let graph = Array.make 32 [] in
  let floats = Array.make 32 [] in
  List.iter2 (fun (v, ct) (_, targets) ->
    if is_float_type ct then
      floats.(Register.to_int (symbol_float src_ctx v)) <-
        List.map (symbol_float tgt_ctx) targets
    else begin
      let src_r1 = symbol_location1 src_ctx v in
      let src_r2 = symbol_location2 src_ctx v in
      let tgt_regs1 = List.map (symbol_location1 tgt_ctx) targets in
      let tgt_regs2 = List.map (symbol_location2 tgt_ctx) targets in
      if is_ext_type ct then
        graph.(Register.to_int src_r2) <- tgt_regs2
      else begin
        graph.(Register.to_int src_r1) <- tgt_regs1;
        graph.(Register.to_int src_r2) <- tgt_regs2
      end
    end
  ) src_ctx usage;
  (Array.to_list graph, Array.to_list floats)

(* ========================================================================= *)
(* Label/Definition Indexing                                                 *)
(* ========================================================================= *)

type label_map = int Path.tbl

let make_label_map (defs: checked_definition Path.tbl) : label_map =
  let lst = Path.to_list defs in
  let indexed = List.mapi (fun i (p, _) -> (p, i)) lst in
  Path.of_list indexed

let label_index (lmap: label_map) (p: Path.t) : int =
  match Path.find_opt p lmap with
    Some i -> i
  | None -> failwith ("undefined label: " ^ Path.name p)

(* ========================================================================= *)
(* Direct Branch Optimization                                                *)
(* ========================================================================= *)
(* For definitions that start with CSwitch (like foo.mono functions), we emit
   direct-entry labels that skip the switch dispatch. When we see:
     let v = ctor(args); jump foo.mono(v)
   we can instead jump directly to foo.mono's branch for ctor, passing args
   directly instead of packing them into a constructor and unpacking. *)

(** Info about a definition that starts with CSwitch *)
type switch_def_info =
  { dec: dec                        (* The type being switched on *)
  ; tail_ctx_size: int              (* Size of context after scrutinee *)
  ; branch_xtors: Path.t list       (* List of xtors handled by branches *)
  }

type switch_defs_map = switch_def_info Path.tbl

(** Build map of definitions that start with CSwitch *)
let make_switch_defs_map (defs: checked_definition Path.tbl) : switch_defs_map =
  let extract_switch_info (def: checked_definition) : switch_def_info option =
    match def.body with
      CSwitch { dec; tail_ctx; branches; _ } ->
        Some { dec
             ; tail_ctx_size = List.length tail_ctx
             ; branch_xtors = List.map (fun b -> b.xtor) branches
             }
    | _ -> None
  in
  Path.of_list (List.filter_map (fun (p, def) ->
    match extract_switch_info def with
      Some info -> Some (p, info)
    | None -> None
  ) (Path.to_list defs))

(** Direct-entry label for definition N, branch with original_index I *)
let direct_entry_label (def_idx: int) (branch_idx: int) : string =
  "lab" ^ string_of_int def_idx ^ "d" ^ string_of_int branch_idx

(* ========================================================================= *)
(* A Copy That Is Matched                                                    *)
(* ========================================================================= *)
(* A value is copied and one copy matched at once: a function is kept for
  later and called now. The copy would raise the count, and the match
  find the block shared, lower the count and share what the block holds.
  Instead the copy gets no count and the match shares what the block
  holds: the count is not read or written. Between the two the count is
  one too low, so nothing may drop a value there: it could be another
  copy, and its block would be taken for free. *)

(** The variable that the code from a command matches before it branches
    or leaves, under its name at the command, if it is neither copied nor
    bound on the way and no value with a block is dropped there *)
let rec matched_next (cmd: checked_command) : var option =
  (* Through a command that leaves these variables as they are *)
  let after ?(but=[]) (rest: ctx) body =
    match matched_next body with
      Some v when List.exists (fun (x, _) -> Ident.equal x v) rest
          && not (List.exists (Ident.equal v) but) ->
        Some v
    | _ -> None in
  match cmd with
    CSwitch { v; _ } -> Some v
  | CSubstitute { src_ctx; mapping; body; _ } ->
      let targets x = List.filter (fun (_, src) -> Ident.equal src x) mapping in
      let drops = List.exists (fun (x, ct) ->
        not (is_ext_type ct) && targets x = []) src_ctx in
      (match matched_next body with
        Some v when not drops ->
          (match List.find_opt (fun (tgt, _) -> Ident.equal tgt v) mapping with
            Some (_, src) when List.length (targets src) = 1 -> Some src
          | _ -> None)
      | _ -> None)
  | CLet { tail_ctx; body; _ } | CFill { tail_ctx; body; _ }
  | CUnfold { tail_ctx; body; _ } -> after tail_ctx body
  | CNew { remaining_ctx; body; _ } -> after remaining_ctx body
  | CNewInt { remaining_ctx; cont_body; _ }
  | CNewDest { remaining_ctx; cont_body; _ } -> after remaining_ctx cont_body
  | CLit { ctx; body; _ } | CBinop { ctx; body; _ } | CUnop { ctx; body; _ }
  | CExtern { ctx; body; _ } | CAlloc { ctx; body; _ } -> after ctx body
  | CTake { ctx; p; body; _ } -> after ~but:[p] ctx body
  | CPut { ctx; p; v; body; _ } -> after ~but:[p; v] ctx body
  | CInvoke _ | CJump _ | CAxiom _ | CAxiomDest _ | CIf _ | CRet _
  | CEnd _ -> None

(** At a substitute, given as (target, source): a source with a block that
    is copied, and the copy of it that the body matches next *)
let lent_copy (src_ctx: ctx) (mapping: (var * var) list)
    (body: checked_command) : (var * var) option =
  match matched_next body with
    None -> None
  | Some v ->
      List.find_map (fun (tgt, src) ->
        let copies =
          List.filter (fun (_, s) -> Ident.equal s src) mapping in
        if Ident.equal tgt v && List.length copies > 1
           && List.exists (fun (x, ct) ->
                Ident.equal x src && not (is_ext_type ct)) src_ctx
        then Some (src, v) else None) mapping

(* ========================================================================= *)
(* Block Reuse                                                               *)
(* ========================================================================= *)
(* A method of a continuation gives its frame back and often makes the next
  frame at once (two calls in a row); a match often builds the next value
  (a loop that takes a cell and makes one). The block then waits in
  Register.held and is the new block: no list is read or written. A value
  that goes back to its own field is not stored again, like a variable in
  a stack frame, and not even loaded if nothing reads it on the way.
  A frame whose method makes no closure next but a value (a call, then
  the result is built) is the block of that value: see taken_by.
  A matched block that may be shared is tested. One that is shared stays,
  and the code up to the store is there a second time for it, as it is
  without a held block: see code_entry. *)

(** Whether the values of a context, and one more, leave Register.held *)
let leaves_held (ctx: ctx) : bool =
  Register.below_held (2 * List.length ctx + 1)

(** The store of a block of the kind that the code from a command comes to
    before it branches or leaves, with Register.held free on the way: None
    if there is none. Else, of the values kept in a block that was released
    just before, those that the store would put back as they are: under
    their names at the store, loaded if something on the way reads them.
    tested: that block may be shared. So it is not linear and has a 0 in
    the first word of each int; and the code up to the store is made
    twice, which is not done for the methods of a closure, nor where a
    copy is lent. *)
let rec stores_next (decs: dec Path.tbl) (kind: kind) ~(tested: bool)
    (kept: kept list) (cmd: checked_command) : kept list option =
  let read (vars: var list) =
    List.map (fun c ->
      if List.exists (Ident.equal c.var) vars then { c with loaded = true }
      else c) kept in
  let on ?(reads=[]) body = stores_next decs kind ~tested (read reads) body in
  (* A block that is unread has no first word for an int. One that is not
    needs a 0 there. *)
  let put_back ~unread (vs: ctx) =
    List.concat (List.mapi (fun i (v, ct) ->
      List.filter (fun c ->
        Ident.equal c.var v && c.field = Offset.fields_per_block - 1 - i
        && (unread || tested || not (is_ext_type ct))) kept
    ) (take Offset.fields_per_block vs)) in
  if not (leaves_held (get_ctx cmd)) then None
  else
  match cmd with
    CLet { v; dec; xtor; args; tail_ctx; body; _ }
    when kind = Data && args <> [] && not (is_thunk xtor) ->
      (* Not a value that may go straight to a clause, without a block *)
      (match body with
        CJump { args = [(u, _)]; _ } when Ident.equal u v && tail_ctx = [] ->
          None
      | _ ->
          let unread = dec_linear ~always:true decs dec ~producer:true in
          Some (put_back ~unread args))
  | CNew { dec; captured_ctx; _ } when kind = Closure && captured_ctx <> [] ->
      Some (put_back ~unread:(dec_linear decs dec ~producer:false) captured_ctx)
  | (CNewInt { captured_ctx; _ } | CNewDest { captured_ctx; _ })
    when kind = Closure && captured_ctx <> [] ->
      Some (put_back ~unread:true captured_ctx)
  (* The block of the value that the destination gets *)
  | CUnfold { xtor; _ } when kind = Data && not (is_thunk xtor) -> Some []
  | (CNew _ | CNewInt _ | CNewDest _) when tested -> None
  | CSubstitute { src_ctx; mapping; body; _ }
    when tested && lent_copy src_ctx mapping body <> None -> None
  | CSubstitute { mapping; body; _ } ->
      stores_next decs kind ~tested (moved mapping kept) body
  | CLet { args; body; _ } -> on ~reads:(List.map fst args) body
  | CNew { captured_ctx; body; _ } -> on ~reads:(List.map fst captured_ctx) body
  | CNewInt { captured_ctx; cont_body; _ }
  | CNewDest { captured_ctx; cont_body; _ } ->
      on ~reads:(List.map fst captured_ctx) cont_body
  | CLit { body; _ } | CAlloc { body; _ } -> on body
  | CBinop { x; y; body; _ } ->
      on ~reads:(match y with
          Common.External.Variable y -> [x; y]
        | Common.External.Literal _ -> [x]) body
  | CUnop { x; body; _ } -> on ~reads:[x] body
  | CExtern { args; body; _ } -> on ~reads:args body
  | CFill { d; v; body; _ } | CPut { p = d; v; body; _ } ->
      on ~reads:[d; v] body
  | CUnfold { d; body; _ } | CTake { p = d; body; _ } -> on ~reads:[d] body
  | CSwitch _ | CInvoke _ | CJump _ | CAxiom _ | CAxiomDest _ | CIf _
  | CRet _ | CEnd _ -> None

(** The store that takes the first block of a method (Closure) or a clause
    (Data) with the values xs, if its body comes to one: the kind of that
    store, and the values that stay in the block, under their names in
    xs. A frame is the block of the next closure, or else of the data
    that its method builds. Not a frame with a value of a data type: that
    value has its block from the list for data, and a structure with
    blocks from both lists does not lie in the order it is read in. *)
let taken_by (decs: dec Path.tbl) (kind: kind) ~(unique: bool) (xs: ctx)
    (body: checked_command) : (kind * kept list) option =
  let first = List.mapi (fun i (x, _) ->
    { var = x; field = Offset.fields_per_block - 1 - i; loaded = false }
  ) (take Offset.fields_per_block xs) in
  let holds_data =
    List.exists (fun (_, ct) ->
      match ct with
        Prd (Sgn (name, _)) ->
          (match Path.find_opt name decs with
            Some dec -> dec.data_sort = Common.Types.Data
          | None -> false)
      | _ -> false) xs in
  let next =
    match stores_next decs kind ~tested:(not unique) first body with
      Some kept -> Some (kind, kept)
    | None when kind = Closure && not holds_data ->
        Option.map (fun kept -> (Data, kept))
          (stores_next decs Data ~tested:false first body)
    | None -> None in
  Option.map (fun (taker, kept) ->
    (taker, List.map (fun (c: kept) ->
      { c with var = (List.find (fun (f: kept) -> f.field = c.field) first).var }
    ) kept)) next

(* ========================================================================= *)
(* Roots                                                                     *)
(* ========================================================================= *)
(* Only the root of an alloc leads to its value through another block, and
  a match has to look for one only where one can come. A root is followed
  from its alloc: by its name through the code, and by its place where it
  is an argument: of a constructor or a method, to where the clause or the
  method binds it, and of a jump, to the parameter of the definition. A
  root that is filled into a destination or put at an address is out of
  sight: then every match looks. *)

let root_matches (defs: checked_definition Path.tbl) : roots =
  (* The arguments that a root reaches: of an xtor or a definition *)
  let places = ref [] in
  let anywhere = ref false in
  let matches = ref [] in
  let grown = ref true in
  let reaches path i =
    List.exists (fun (p, j) -> i = j && Path.equal p path) !places in
  let is_root roots v = List.exists (Ident.equal v) roots in
  let incoming path (args: ctx) =
    List.filteri (fun i _ -> reaches path i) (List.map fst args) in
  let outgoing roots path (args: ctx) =
    List.iteri (fun i (v, _) ->
      if is_root roots v && not (reaches path i) then begin
        places := (path, i) :: !places;
        grown := true
      end) args in
  let among roots (ctx: ctx) =
    List.filter (fun r -> List.exists (fun (x, _) -> Ident.equal x r) ctx)
      roots in
  let rec walk (roots: var list) (cmd: checked_command) : unit =
    match cmd with
      CAlloc { ctx; v; body; _ } -> walk (v :: among roots ctx) body
    | CSubstitute { mapping; body; _ } ->
        walk (List.filter_map (fun (target, source) ->
          if is_root roots source then Some target else None) mapping) body
    | CLet { xtor; args; tail_ctx; body; _ } ->
        outgoing roots xtor args;
        walk (among roots tail_ctx) body
    | CSwitch { v; tail_ctx; branches; _ } ->
        if is_root roots v && not (List.memq cmd !matches) then
          matches := cmd :: !matches;
        List.iter (fun (b: checked_branch) ->
          walk (incoming b.xtor b.args @ among roots tail_ctx) b.body
        ) branches
    | CNew { captured_ctx; remaining_ctx; branches; body; _ } ->
        List.iter (fun (b: checked_branch) ->
          walk (among roots captured_ctx @ incoming b.xtor b.args) b.body
        ) branches;
        walk (among roots remaining_ctx) body
    | CNewInt { captured_ctx; remaining_ctx; branch_body; cont_body; _ }
    | CNewDest { captured_ctx; remaining_ctx; branch_body; cont_body; _ } ->
        walk (among roots captured_ctx) branch_body;
        walk (among roots remaining_ctx) cont_body
    | CInvoke { xtor; args; _ } -> outgoing roots xtor args
    | CJump { label; args; _ } -> outgoing roots label args
    | CFill { v; body; _ } | CPut { v; body; _ } ->
        if is_root roots v then anywhere := true;
        walk (among roots (get_ctx body)) body
    | CUnfold { body; _ } | CTake { body; _ } ->
        walk (among roots (get_ctx body)) body
    | CLit { body; _ } | CBinop { body; _ } | CUnop { body; _ }
    | CExtern { body; _ } -> walk roots body
    | CIf { then_cmd; else_cmd; _ } ->
        walk roots then_cmd;
        walk roots else_cmd
    | CAxiom _ | CAxiomDest _ | CRet _ | CEnd _ -> ()
  in
  while !grown do
    grown := false;
    List.iter (fun (path, (def: checked_definition)) ->
      walk (incoming path def.params) def.body) (Path.to_list defs)
  done;
  { anywhere = !anywhere; matches = !matches }

(* ========================================================================= *)
(* Main Code Generation                                                      *)
(* ========================================================================= *)

(*
  Compile a checked command to AARCH64 assembly.
  The context is embedded in each AST node, so no manual threading needed.
  
  switch_defs: map of definitions that start with CSwitch, used for
  direct-branch optimization.
*)

let rec code_command (lmap: label_map) (switch_defs: switch_defs_map)
    (cmd: checked_command) : code state =
  let* live = live_at (get_ctx cmd) in
  let* code = command_code lmap switch_defs cmd in
  with_aside (live :: code)

and command_code (lmap: label_map) (switch_defs: switch_defs_map)
    (cmd: checked_command) : code state =
  match cmd with
  (* Substitute: explicit structural rules *)
    CSubstitute { src_ctx; mapping; tgt_ctx; body } ->
      let usage = transpose src_ctx mapping in
      let* () = substitute_lent mapping in
      (* A copy that the code matches next is lent: it is not counted *)
      let lent = lent_copy src_ctx mapping body in
      let* () = match lent with Some (_, v) -> lend v | None -> return () in
      let counted = List.map (fun (x, targets) ->
        match lent with
          Some (y, v) when Ident.equal x y ->
            (x, List.filter (fun t -> not (Ident.equal t v)) targets)
        | _ -> (x, targets)) usage in
      let* weaken_contract = code_weakening_contraction src_ctx counted in
      (* A value that waits in the held block has no register to move *)
      let* unloaded = substitute_held mapping in
      let moves = List.map (fun (v, targets) ->
        (v, if List.exists (Ident.equal v) unloaded then [] else targets)
      ) usage in
      let (graph, floats) = connections src_ctx tgt_ctx moves in
      let exchange = code_exhange graph @ code_float_exchange floats in
      let* rest = code_command lmap switch_defs body in
      let* () = nothing_lent in
      return (weaken_contract @ exchange @ rest)

  (* Jump to label - move args to target positions then branch *)
  | CJump { ctx; label; args } ->
      let idx = label_index lmap label in
      let num_args = List.length args in
      (* Move args from current positions to target positions.
        args[i] should go to position (num_args - 1 - i) from end.
        We build a graph of register moves and use exchange algorithm. *)
      let graph = Array.make 32 [] in
      let floats = Array.make 32 [] in
      let targets = ref [] in
      List.iteri (fun i (arg, ct) ->
        let src_r2 = symbol_location2 ctx arg in
        let tgt_pos = num_args - 1 - i in
        let tgt_r2 = Register.location (2 * tgt_pos + 1) in
        if is_float_type ct then
          floats.(Register.to_int (symbol_float ctx arg)) <-
            [Register.float_location tgt_pos]
        else if is_ext_type ct then begin
          graph.(Register.to_int src_r2) <- [tgt_r2];
          targets := tgt_r2 :: !targets
        end else begin
          let src_r1 = symbol_location1 ctx arg in
          let tgt_r1 = Register.location (2 * tgt_pos) in
          graph.(Register.to_int src_r1) <- [tgt_r1];
          graph.(Register.to_int src_r2) <- [tgt_r2];
          targets := tgt_r1 :: tgt_r2 :: !targets
        end
      ) args;
      let exchange =
        code_exhange (Array.to_list graph) @
        code_float_exchange (Array.to_list floats) in
      return (exchange @ [LIVE !targets; B ("lab" ^ string_of_int idx)])

  (* Let: construct data value 
     
    OPTIMIZATION: If body is `jump target(v)` where v is the just-constructed
    value and target starts with a switch on this type, we can jump directly
    to target's branch for this xtor, passing args directly. This eliminates:
    - Storing args to block
    - Setting tag
    - Loading args from block in target's branch *)
  | CLet { ctx=_; v; v_typ; dec; xtor; args; tail_ctx; body } ->
      let try_direct_branch () =
        match body with
          CJump { label = target; args = [(jump_v, _)]; _ }
            when Ident.equal jump_v v && tail_ctx = [] ->
            (match Path.find_opt target switch_defs with
              Some info when info.tail_ctx_size = 0
                  && List.exists (Path.equal xtor) info.branch_xtors ->
                let branch_idx =
                  match List.find_opt (fun (x: xtor) ->
                    Path.equal x.name xtor
                  ) dec.xtors
                  with
                    Some x -> x.original_index
                  | None -> 0
                in
                Some (label_index lmap target, branch_idx)
            | _ -> None)
        | _ -> None
      in
      (match try_direct_branch () with
        Some (target_idx, branch_idx) ->
          (* With both tails empty the args already sit where the branch expects them *)
          return [B (direct_entry_label target_idx branch_idx)]
      | None when is_thunk xtor ->
          (* v has the registers of what the thunk holds *)
          code_command lmap switch_defs body
      | None ->
          (* Normal path: construct the value *)
          let new_ctx = (v, v_typ) :: tail_ctx in
          let tag_reg = symbol_location2 new_ctx v in
          (* Use original_index to get consistent tag across filtered/unfiltered xtor lists *)
          let xtor_idx = 
            let rec find_xtor = function
                [] -> failwith
                  (Printf.sprintf "Compilation error: xtor '%s' not found!\n" (Path.name xtor))
              | (y: xtor) :: _ when Path.equal y.name xtor -> y.original_index
              | _ :: rest -> find_xtor rest
            in find_xtor dec.xtors
          in
          (* Not for data that is linear by a type argument: a match in
            code where that argument is a variable tests the count *)
          let* unread = linear ~always:true dec ~producer:true in
          (* The block pointer is at fresh_location1 tail_ctx after store completes.
            This is the same as symbol_location1 new_ctx v. *)
          let block_reg = fresh_location1 tail_ctx in
          let tag = MOVI (tag_reg, Int64.of_int (Offset.jump_length xtor_idx)) in
          (* FIX: Store tag to block's data_tag IMMEDIATELY to avoid exchange corruption.
            This ensures CFill (and CSwitch) can load the correct tag from memory
            even if register exchanges corrupt tag_reg before they access it.
             
            BUT: For zero-argument constructors, block_reg will be 0 (no block
            allocated). In that case, just set the tag and don't try to store
            to memory - the value is just a tag with no associated data. *)
          if List.length args = 0 then
            (* Zero-arg constructor: no block, just set tag *)
            let* stores = store ~unread args tail_ctx in
            let* rest = code_command lmap switch_defs body in
            return (stores @ tag :: rest)
          else
            (* Non-zero args: store tag to block's data_tag *)
            let* ends = ends_here in
            let* (join, has_tag) = held_data in
            (* A held block of this constructor has the tag *)
            let tagged =
              Option.fold ~none:false ~some:(Path.equal xtor) has_tag in
            (* Store args - context is args @ tail_ctx *)
            let* stores = store ~unread args tail_ctx in
            let* rest = after_store lmap switch_defs ends join body in
            return (
              stores @ tag ::
              (if tagged then []
               else STR (tag_reg, block_reg, Offset.data_tag) :: []) @
              rest))

  (* Switch: pattern match on data 
     
    IMPORTANT: Tags are based on original_index (for consistent GADT handling):
    a clause is found by the original_index of its constructor, also when
    some constructors have no clause.
    
    A value with a block has its tag in the block; a zero-arg constructor
    has no block and its tag in the register. *)
  | CSwitch { ctx; v; branches = [{ xtor; body; _ }]; _ } when is_thunk xtor ->
      let* borrowed = take_lent v in
      let* rooted = meets_root cmd in
      let* body_code = code_command lmap switch_defs body in
      let* unwrap =
        unwrap_thunk ~borrowed ~rooted (symbol_location1 ctx v)
          (symbol_location2 ctx v) in
      return (unwrap @ body_code)
  | CSwitch { ctx; v; v_typ=_; dec; tail_ctx; branches; _ } ->
      let tag_reg = symbol_location2 ctx v in
      let block_reg = symbol_location1 ctx v in
      let* base_lab = fresh_label in
      (* Look up original_index for each branch's xtor *)
      let get_original_index xtor_path =
        match List.find_opt (fun (x: xtor) -> Path.equal x.name xtor_path) dec.xtors with
          Some x -> x.original_index
        | None -> 0  (* fallback - shouldn't happen *)
      in
      let* unique = linear dec ~producer:true in
      let* borrowed = take_lent v in
      if borrowed && unique then failwith "a linear value is lent";
      let* clauses =
        code_clauses_sparse lmap switch_defs ~borrowed unique tail_ctx branches
          get_original_index
      in
      let* load = tag_code ~borrowed cmd branches block_reg tag_reg in
      return (load @ dispatch tag_reg base_lab clauses)

  (* New: create codata value 
     
    IMPORTANT: Tags are based on original_index (for consistent GADT handling).
    The code begins with the direct method, the jumps to the others lie
    before it: see method_table.
    
    REGISTER COLLISION FIX: When captured_ctx has exactly 1 element, captured_ctx[0]
    in ctx and k in new_ctx end up at the same position from end, causing their loc2
    registers to collide. The ADR would then contaminate data registers during
    CSubstitute exchanges in the body.
    
    Fix: Store captured_ctx BEFORE computing the code address. The stores read from
    ctx registers and write to memory. Then ADR can safely overwrite any register
    since the original values are already in memory. This ensures the code address
    never contaminates data that gets stored. *)
  | CNew { ctx=_; k; k_typ; dec; captured_ctx; remaining_ctx; branches; body } ->
      (* Body runs in (k, k_typ) :: remaining_ctx *)
      let new_ctx = (k, k_typ) :: remaining_ctx in
      let tab_reg = symbol_location2 new_ctx k in
      (* Look up original_index for each branch's xtor *)
      let get_original_index xtor_path =
        match List.find_opt (fun (x: xtor) -> Path.equal x.name xtor_path) dec.xtors with
          Some x -> x.original_index
        | None -> 0
      in
      let* direct = direct_method dec in
      let indices = branch_indices get_original_index branches in
      (* A continuation (a consumer of data), a linear function or object.
        Its methods are the only code that enters it. *)
      let* unique = linear dec ~producer:false in
      (* store captured_ctx with remaining_ctx as tail:
        context for register lookup is captured_ctx @ remaining_ctx *)
      let* stores =
        store ~closure:true ~unread:unique captured_ctx remaining_ctx in
      let* base_lab = fresh_label in
      let* rest = code_command lmap switch_defs body in
      let* branch_codes =
        code_methods_sparse lmap switch_defs unique captured_ctx branches
          base_lab get_original_index
      in
      let (first, others) =
        List.partition (fun (idx, _) -> idx = direct)
          (List.combine indices branch_codes) in
      return (
        stores @
        ADR (tab_reg, label base_lab) ::
        rest @
        method_table base_lab ~direct indices @
        LAB (label base_lab) ::
        List.concat_map snd (first @ others))

  (* Invoke: call codata method 
     
    Args are already at tail positions (0..n-1) from substitution.
    We just move block pointer and branch.
     
    IMPORTANT: Use original_index for consistent GADT handling.
     
    Method expects:
    - Block at fresh_location1(args) = X(reserved + 2*len(args))
    - Args already in place at positions 0..n-1 from end *)
  | CInvoke { ctx; v; dec; xtor; args; _ } ->
      let tab_reg = symbol_location2 ctx v in
      let block_reg = symbol_location1 ctx v in
      let this_reg = fresh_location1 args in  (* Block goes here *)
      (* Use original_index for consistent tag across filtered/unfiltered xtor lists *)
      let xtor_idx = 
        match List.find_opt (fun (y: xtor) -> Path.equal y.name xtor) dec.xtors with
          Some y -> y.original_index
        | None -> 0
      in
      let* direct = direct_method dec in
      (* Args are already in place at positions 0..n-1.
        We just need to move block pointer and branch.
        Use exchange graph to safely handle overlapping moves. *)
      let graph = Array.make 32 [] in
      (* tab_reg -> X2 (Register.temp) - save code pointer for branch *)
      if not (Register.equal tab_reg Register.temp) then
        graph.(Register.to_int tab_reg) <- Register.temp :: graph.(Register.to_int tab_reg);
      (* block_reg -> this_reg - move block pointer to where method expects it *)
      if not (Register.equal block_reg this_reg) then
        graph.(Register.to_int block_reg) <- this_reg :: graph.(Register.to_int block_reg);
      let substitute = code_exhange (Array.to_list graph) in
      (* The method reads its block and its arguments, the jump the address *)
      let live = LIVE (this_reg :: Register.temp :: live args) in
      return (
        substitute @
        live ::
        (if xtor_idx = direct then
          BR Register.temp :: []
        else
          SUBI (Register.temp, Register.temp,
            Offset.jump_length (method_slot ~direct xtor_idx)) ::
          BR Register.temp :: []))

  (* Axiom: cut between producer and consumer
     
    Exactly like CInvoke but for Cns (Ext _) - a single-method codata.
    
    After CSubstitute with [k; v] ordering:
    - k at position 1 → r1 = X5 (this), r2 = X6 (code)  
    - v at position 0 → r2 = X4 (arg), or D16 for a float
    
    Everything is already in place! Just save code pointer and branch. *)
  | CAxiom { ctx; k; _ } ->
      let k_code_reg = symbol_location2 ctx k in
      return (
        MOVR (Register.temp, k_code_reg) ::   (* Save code ptr to X2 *)
        LIVE (Register.temp :: List.filter (fun r ->
          not (Register.equal r k_code_reg)) (live ctx)) ::
        BR Register.temp :: [])               (* Branch via X2 *)

  (* AxiomDest: cut between dest producer and dest consumer
    Like CAxiom but for dest(T) type. Same calling convention. *)
  | CAxiomDest { ctx; k; _ } ->
      let k_code_reg = symbol_location2 ctx k in
      return (
        MOVR (Register.temp, k_code_reg) ::   (* Save code ptr to X2 *)
        LIVE (Register.temp :: List.filter (fun r ->
          not (Register.equal r k_code_reg)) (live ctx)) ::
        BR Register.temp :: [])               (* Branch via X2 *)

  (* Literal: create integer value *)
  | CLit { ctx; n; v; body } ->
      let new_ctx = (v, Prd (Ext Int)) :: ctx in
      let* rest = code_command lmap switch_defs body in
      return (
        MOVI (symbol_location2 new_ctx v, n) ::
        rest)

  (* NewInt: create a consumer of an int or a float (continuation)
     
    - Block at fresh_location1(tail_ctx) where tail_ctx = [param]
    - Arg incoming at X4 (r1 slot, safe since method saves before loading)
    - A float arg comes in the float register of that place, where the
      method has its parameter
    
    k uses two registers just like CNew codata:
    - symbol_location1(k_ctx, k) = block pointer (captured environment)
    - symbol_location2(k_ctx, k) = code address *)
  | CNewInt { ctx=_; ty; k; param; captured_ctx; remaining_ctx; branch_body; cont_body } ->
      (* Body runs in k :: remaining_ctx (like CNew) *)
      let new_ctx = (k, cns (Ext ty)) :: remaining_ctx in
      let k_block_reg = symbol_location1 new_ctx k in  (* r1 = block pointer *)
      let k_code_reg = symbol_location2 new_ctx k in   (* r2 = code address *)
      (* Arg incoming at X4, matching CAxiom's convention *)
      let arg_incoming_reg = Register.location 1 in (* X4 *)
      (* Method context after load = captured_ctx @ [param] *)
      let param_ctx = captured_ctx @ [(param, Prd (Ext ty))] in
      let arg_expected_reg = symbol_location2 param_ctx param in
      (* tail_ctx for load/release = [param] *)
      let tail_ctx = [(param, Prd (Ext ty))] in
      let* stores =
        store ~closure:true ~unread:true captured_ctx remaining_ctx in
      let* base_lab = fresh_label in
      let* cont = code_command lmap switch_defs cont_body in
      (* Method: load captured vars from block. After load, context is captured_ctx @ tail_ctx.
        A continuation: linear in the Axil check, so its blocks are not shared. *)
      let* method_code =
        code_entry lmap switch_defs Closure true captured_ctx tail_ctx
          branch_body in
      (* After stores, block pointer is at fresh_location1 remaining_ctx.
        Set k's two registers: r1 = block, r2 = code address *)
      let this_reg = fresh_location1 remaining_ctx in
      return (
        stores @
        (* k_block_reg = block pointer *)
        MOVR (k_block_reg, this_reg) ::
        (* k_code_reg = code address (direct, not stored in block) *)
        ADR (k_code_reg, "lab" ^ string_of_int base_lab) ::
        cont @
        LAB ("lab" ^ string_of_int base_lab) ::
        (* Move incoming arg directly to expected position (above load range) *)
        (if ty = Float then []
         else MOVR (arg_expected_reg, arg_incoming_reg) :: []) @
        method_code)

  (* NewDest: create dest consumer (continuation)
    Like CNewInt but for dest(ty) type. *)
  | CNewDest { ctx=_; k; d; ty; captured_ctx; remaining_ctx; branch_body; cont_body } ->
      (* Body runs in k :: remaining_ctx (like CNew) *)
      let new_ctx = (k, cns (Dest ty)) :: remaining_ctx in
      let k_block_reg = symbol_location1 new_ctx k in  (* r1 = block pointer *)
      let k_code_reg = symbol_location2 new_ctx k in   (* r2 = code address *)
      (* Arg incoming at X4, matching CAxiomDest's convention *)
      let arg_incoming_reg = Register.location 1 in (* X4 *)
      (* Method context after load = captured_ctx @ [d] *)
      let d_ctx = captured_ctx @ [(d, Prd (Dest ty))] in
      let arg_expected_reg = symbol_location2 d_ctx d in
      (* tail_ctx for load/release = [d] *)
      let tail_ctx = [(d, Prd (Dest ty))] in
      let* stores =
        store ~closure:true ~unread:true captured_ctx remaining_ctx in
      let* base_lab = fresh_label in
      let* cont = code_command lmap switch_defs cont_body in
      (* Method: load captured vars from block. After load, context is captured_ctx @ tail_ctx.
        A continuation: linear in the Axil check, so its blocks are not shared. *)
      let* method_code =
        code_entry lmap switch_defs Closure true captured_ctx tail_ctx
          branch_body in
      (* After stores, block pointer is at fresh_location1 remaining_ctx.
        Set k's two registers: r1 = block, r2 = code address *)
      let this_reg = fresh_location1 remaining_ctx in
      return (
        stores @
        (* k_block_reg = block pointer *)
        MOVR (k_block_reg, this_reg) ::
        (* k_code_reg = code address (direct, not stored in block) *)
        ADR (k_code_reg, "lab" ^ string_of_int base_lab) ::
        cont @
        LAB ("lab" ^ string_of_int base_lab) ::
        (* Move incoming arg directly to expected position (above load range) *)
        MOVR (arg_expected_reg, arg_incoming_reg) ::
        method_code)

  (* Binop: a builtin operator on two values; a bool is 1 or 0. A literal
    is part of the instruction if it fits; else it is loaded into the
    register of the result first. The operands of a float operator are
    in float registers, and so is its result unless it compares. *)
  | CBinop { ctx; op; x; y; v; body } ->
      let open Common.External in
      let (_, _, result) = binop_words op in
      let new_ctx = (v, Prd (Ext result)) :: ctx in
      let x_reg = symbol_location2 ctx x in
      let v_reg = symbol_location2 new_ctx v in
      let* rest = code_command lmap switch_defs body in
      let small = match y with
          Literal n when 0L <= n && n < 4096L -> Some (Int64.to_int n)
        | _ -> None in
      let (y_reg, load) = match y with
          Variable y -> (symbol_location2 ctx y, [])
        | Literal n -> (v_reg, [MOVI (v_reg, n)]) in
      let code = match op, small with
          Add, Some n -> [ADDI (v_reg, x_reg, n)]
        | Sub, Some n -> [SUBI (v_reg, x_reg, n)]
        | Eq, Some n -> [CMPI (x_reg, n); CSETEQ v_reg]
        | Lt, Some n -> [CMPI (x_reg, n); CSETLT v_reg]
        | Add, None -> load @ [ADD (v_reg, x_reg, y_reg)]
        | Sub, None -> load @ [SUB (v_reg, x_reg, y_reg)]
        | Mul, _ -> load @ [MUL (v_reg, x_reg, y_reg)]
        | Div, _ -> load @ [SDIV (v_reg, x_reg, y_reg)]
        (* x % y = x - (x / y) * y *)
        | Rem, _ ->
            load @
            [SDIV (Register.temp, x_reg, y_reg);
             MSUB (v_reg, Register.temp, y_reg, x_reg)]
        | Eq, None -> load @ [CMPR (x_reg, y_reg); CSETEQ v_reg]
        | Lt, None -> load @ [CMPR (x_reg, y_reg); CSETLT v_reg]
        | And, _ -> load @ [AND (v_reg, x_reg, y_reg)]
        | Or, _ -> load @ [ORR (v_reg, x_reg, y_reg)]
        | Poke, _ -> load @ [STR (y_reg, x_reg, 0); MOVR (v_reg, y_reg)]
        | Poke8, _ -> load @ [STRB (y_reg, x_reg, 0); MOVR (v_reg, y_reg)]
        | Slot, _ ->
            load @ [ADDSL (v_reg, x_reg, y_reg, 3); ADDI (v_reg, v_reg, 8)]
        | (FAdd | FSub | FMul | FDiv | FEq | FLt), _ ->
            let x_d = symbol_float ctx x in
            let y_d = match y with
                Variable y -> symbol_float ctx y
              | Literal _ -> failwith "a float operator on a literal" in
            let v_d = symbol_float new_ctx v in
            (match op with
              FAdd -> [FADD (v_d, x_d, y_d)]
            | FSub -> [FSUB (v_d, x_d, y_d)]
            | FMul -> [FMUL (v_d, x_d, y_d)]
            | FDiv -> [FDIV (v_d, x_d, y_d)]
            | FEq -> [FCMP (x_d, y_d); CSETEQ v_reg]
            | _ -> [FCMP (x_d, y_d); CSETMI v_reg])
      in
      return (code @ rest)

  (* Unop: a builtin operator on one value *)
  | CUnop { ctx; op; x; v; body } ->
      let new_ctx =
        (v, Prd (Ext (snd (Common.External.unop_words op)))) :: ctx in
      let x_reg = symbol_location2 ctx x in
      let v_reg = symbol_location2 new_ctx v in
      let* rest = code_command lmap switch_defs body in
      let code = match op with
          Not -> [EORI (v_reg, x_reg, 1)]
        | Peek -> [LDR (v_reg, x_reg, 0)]
        | Peek8 -> [LDRB (v_reg, x_reg, 0)]
        | Words -> [CALL (Runtime.alloc, [X x_reg], X v_reg, registers_in_use ctx)]
        | Release -> [CALL (Runtime.free, [X x_reg], X v_reg, registers_in_use ctx)]
        (* Does not come back *)
        | Abort -> [CALL (Runtime.abort, [X x_reg], X v_reg, [])]
        | Fork -> [CALL (Runtime.fork, [X x_reg], X v_reg, registers_in_use ctx)]
        (* What stands for a thread is the address of three words. The
          lists of blocks of this thread are there for the first call,
          which waits, and after it the lists to go on with: the driver
          may give others, so that the blocks which threads give back
          come round. The second call gives the result. *)
        | Join ->
            let live = registers_in_use ctx in
            let lists = [Register.heap; Register.free; Register.closures] in
            List.mapi (fun k list -> STR (list, x_reg, Offset.address k)) lists @
            CALL (Runtime.join, [X x_reg], X v_reg, live) ::
            List.mapi (fun k list -> LDR (list, v_reg, Offset.address k)) lists @
            CALL (Runtime.joined, [X v_reg], X v_reg, live) :: []
        | ToFloat -> [SCVTF (symbol_float new_ctx v, x_reg)]
        | ToInt -> [FCVTZS (v_reg, symbol_float ctx x)]
        | OfBits -> [FMOVDX (symbol_float new_ctx v, x_reg)]
        | Bits -> [FMOVXD (v_reg, symbol_float ctx x)]
      in
      return (code @ rest)

  (* Extern: the ints and the floats go to the C function as they are *)
  | CExtern { ctx; f; args; v; body } ->
      let new_ctx = (v, Prd (Ext f.result)) :: ctx in
      let* rest = code_command lmap switch_defs body in
      return (
        CALL (f.symbol, List.map (symbol_place ctx) args,
          symbol_place new_ctx v, registers_in_use ctx) ::
        rest)

  (* If: the flags of the test, and the else branch unless it holds *)
  | CIf { ctx; test; then_cmd; else_cmd } ->
      let* lab = fresh_label in
      let label = "lab" ^ string_of_int lab in
      let* then_code = code_command lmap switch_defs then_cmd in
      let* else_code = code_command lmap switch_defs else_cmd in
      let reg = symbol_location2 ctx in
      let open Common.External in
      let compare x = function
          Variable y -> [CMPR (reg x, reg y)]
        (* What fits into the instruction *)
        | Literal n when 0L <= n && n < 4096L -> [CMPI (reg x, Int64.to_int n)]
        | Literal n -> [MOVI (Register.temp, n); CMPR (reg x, Register.temp)]
      in
      let float_compare x = function
          Variable y -> [FCMP (symbol_float ctx x, symbol_float ctx y)]
        | Literal _ -> failwith "a float comparison with a literal"
      in
      let decide = match test with
          Nonzero v -> [CMPI (reg v, 0); BEQ label]
        | Compare (Equal, x, y) -> compare x y @ [BNE label]
        | Compare (Less, x, y) -> compare x y @ [BGE label]
        | Compare (FloatEqual, x, y) -> float_compare x y @ [BNE label]
        (* Not less, which a NaN is too *)
        | Compare (FloatLess, x, y) -> float_compare x y @ [BPL label]
      in
      return (
        decide @
        then_code @
        LAB label ::
        else_code)

  (* Destination primitives *)

  (* Alloc: allocate uninitialized value and destination.
    After alloc, context = (d, dest(ty))::(v, ty)::ctx
    - v points to the allocated block (loc1=block, loc2=ALLOC_SENTINEL)
    - d is the root destination of that block (loc1=block, loc2=field 0)
    
    The block is marked with indirect_tag. A fill or an unfold writes the
    second words of the fields that are read. *)
  | CAlloc { ctx; v; d; ty; body } ->
      let v_typ = Prd ty in
      let d_typ = Prd (Dest ty) in
      let new_ctx = (d, d_typ) :: (v, v_typ) :: ctx in
      (* Acquire block for v's data *)
      let accu = fresh_location2 ctx in
      let this = fresh_location1 ctx in
      let* acquire = acquire_block accu this in
      (* v's registers in new context *)
      let v_loc1 = symbol_location1 new_ctx v in
      let v_loc2 = symbol_location2 new_ctx v in
      let d_loc1 = symbol_location1 new_ctx d in
      let d_loc2 = symbol_location2 new_ctx d in
      let* rest = code_command lmap switch_defs body in
      let is_ext = match ty with Ext _ -> true | _ -> false in
      if is_ext then
        (* For external types, v uses only loc2 *)
        return (
          acquire @
          MOVR (d_loc1, this) ::
          ADDI (d_loc2, this, Offset.field1 0) ::
          rest)
      else
        return (
          acquire @
          MOVI (Register.temp, Int64.of_int indirect_tag) ::
          STR (Register.temp, this, Offset.data_tag) ::
          clear_blocks this (List.init Offset.fields_per_block Fun.id) @
          MOVR (v_loc1, this) ::  (* v points to block *)
          MOVI (v_loc2, Offset.alloc_sentinel) ::  (* sentinel: tag in memory *)
          MOVR (d_loc1, this) ::  (* d is the root *)
          ADDI (d_loc2, this, Offset.field1 0) ::
          rest)

  (* Fill: store v in the two words of destination d *)
  | CFill { ctx; d; v; ty; body; _ } ->
      let d_loc2 = symbol_location2 ctx d in
      let* rest = code_command lmap switch_defs body in
      return (
        (match ty with
          Ext Float -> STRD (symbol_float ctx v, d_loc2, Offset.address 1) :: []
        | Ext _ -> STR (symbol_location2 ctx v, d_loc2, Offset.address 1) :: []
        | _ ->
            STR (symbol_location1 ctx v, d_loc2, 0) ::
            STR (symbol_location2 ctx v, d_loc2, Offset.address 1) :: []) @
        rest)

  (* Take: v is where p was. Its first register is loaded first, since the
    second one holds the address. What is left at the address is stale. *)
  | CTake { ctx; p; v; ty; body } ->
      let new_ctx = (v, Prd ty) :: List.tl ctx in
      let p_loc2 = symbol_location2 ctx p in
      let* rest = code_command lmap switch_defs body in
      return (
        (match ty with
          Ext _ -> []
        | _ -> LDR (symbol_location1 new_ctx v, p_loc2, 0) :: []) @
        (match ty with
          Ext Float -> LDRD (symbol_float new_ctx v, p_loc2, 8)
        | _ -> LDR (symbol_location2 new_ctx v, p_loc2, 8)) ::
        rest)

  (* Put: the two registers of v go to the two words at p. The words own
    what v owned. A value of an external type is its second register. *)
  | CPut { ctx; p; v; ty; body } ->
      let p_loc2 = symbol_location2 ctx p in
      let* rest = code_command lmap switch_defs body in
      return (
        (match ty with
          Ext _ -> []
        | _ -> STR (symbol_location1 ctx v, p_loc2, 0) :: []) @
        (match ty with
          Ext Float -> STRD (symbol_float ctx v, p_loc2, 8)
        | _ -> STR (symbol_location2 ctx v, p_loc2, 8)) ::
        rest)

  (* Unfold: create subdestinations for constructor arguments.
    - d is destination for type T 
    - xtor is constructor with argument types τi
    - xi_vars become destinations for each argument slot
    Also sets tag on the parent value. 
    
    The root of an alloc has its block already. Any other destination is
    a field, like the tail of a list: the value gets a new block, and the
    field the address of that block. *)
  | CUnfold { xtor; _ } when is_thunk xtor ->
      (* A fill takes a producer: no closure could go where the thunk does *)
      failwith "unfold of a thunk"
  | CUnfold { ctx; xi_vars; d; dec; xtor; tail_ctx; body } ->
      if List.length xi_vars > Offset.fields_per_block then
        failwith ("unfold of a constructor with more than " ^
          string_of_int Offset.fields_per_block ^ " fields: " ^ Path.name xtor);
      (* d at head of context *)
      let d_loc1 = symbol_location1 ctx d in
      let d_loc2 = symbol_location2 ctx d in
      (* Find xtor for tag *)
      let xtor_data = match List.find_opt (fun (x: xtor) ->
          Path.equal x.name xtor) dec.xtors with
        | Some x -> x
        | None -> failwith ("xtor not found in unfold: " ^ Path.name xtor)
      in
      let tag = xtor_data.original_index in
      (* Context after unfold: xi_vars @ tail_ctx *)
      let new_ctx = xi_vars @ tail_ctx in
      (* 'this' holds the block of the value: that of the root, or the one
        that acquire leaves there. A field is the common case: the code for
        the root lies aside. *)
      let accu = fresh_location2 ctx in
      let this = fresh_location1 ctx in
      let* lab_root = fresh_label in
      let* lab_common = fresh_label in
      let* ends = ends_here in
      let* (join, _) = held_data in
      let* held = take_held Data in
      (* A held block is the block; the root has one, and gives it back *)
      let* (acquire, spare, zero) =
        match held with
          None ->
            let* acquire = acquire_block accu this in
            return (acquire, [], [])
        | Some { cleared; zero; _ } ->
            return (
              MOVR (this, Register.held) ::
              (if cleared then []
               else STRZ (this, Offset.reference_count) :: []) @
              (* For Late_moves: the held block is no value any more *)
              LIVE (this :: live ctx) :: [],
              STR (Register.heap, Register.held, Offset.next_element) ::
              MOVR (Register.heap, Register.held) :: [],
              zero) in
      let* () = aside (
        LAB (label lab_root) ::
        spare @
        MOVR (this, d_loc1) ::
        B (label lab_common) :: []) in
      let* rest = after_store lmap switch_defs ends join body in
      (* Argument i is field (fields_per_block - 1 - i), as in store_values *)
      let field i = Offset.fields_per_block - 1 - i in
      (* A fill writes both words of a field, but only the second one for a
        value of an external type; no fill writes a field without argument.
        The root has a 0 in every field since its alloc. *)
      let unwritten =
        List.filter (fun k -> not (List.mem k zero)) (
          List.init (Offset.fields_per_block - List.length xi_vars) Fun.id @
          List.concat (List.mapi (fun i (_, ct) ->
            match ct with Prd (Dest (Ext _)) -> [field i] | _ -> []) xi_vars))
      in
      (* The addresses are taken before the first registers are set: one of
        those may be 'this' *)
      let addresses = List.mapi (fun i (xi, _) ->
        ADDI (symbol_location2 new_ctx xi, this, Offset.field1 (field i))
      ) xi_vars in
      let fields = List.map (fun (xi, _) ->
        MOVI (symbol_location1 new_ctx xi, 0L)) xi_vars in
      return (
        CMPI (d_loc1, 0) ::
        BNE (label lab_root) ::
        acquire @
        STR (this, d_loc2, 0) ::
        MOVI (accu, Offset.alloc_sentinel) ::
        STR (accu, d_loc2, Offset.address 1) ::
        LAB (label lab_common) ::
        MOVI (Register.temp, Int64.of_int (Offset.jump_length tag)) ::
        STR (Register.temp, this, Offset.data_tag) ::
        clear_blocks this unwritten @
        addresses @
        fields @
        rest)

  (* Return: final result, which the driver takes as an int *)
  | CRet { ctx; v; _ } ->
      (match symbol_place ctx v with
        D _ -> failwith "main returns a float: its result is an int"
      | X reg ->
          return (MOVR (Register.return2, reg) :: LIVE [] :: B "cleanup" :: []))

  (* End: terminal *)
  | CEnd _ ->
      return (LIVE [] :: B "cleanup" :: [])

(** Compile a clause (branch of switch).
    tail_ctx: context after consuming scrutinee
    branch.args: binders introduced by this branch
    branch.branch_ctx = branch.args @ tail_ctx
    unique: what is matched is linear, so its blocks are not shared
    borrowed: what is matched stays with another name: see load *)
and code_clause (lmap: label_map) (switch_defs: switch_defs_map)
    ?(borrowed=false) (unique: bool) (tail_ctx: ctx) (branch: checked_branch)
    : code state =
  (* Load args into HEAD positions, tail_ctx stays at TAIL *)
  code_entry lmap switch_defs ~borrowed ~xtor:branch.xtor Data unique
    branch.args tail_ctx branch.body

(** What follows a store of data. Where the code is made a second time
    for a block that is shared, that code ends here and goes to the label
    [ends]; the code with the held block has the label [join] for it. *)
and after_store (lmap: label_map) (switch_defs: switch_defs_map)
    (ends: string option) (join: string option) (body: checked_command)
    : code state =
  match ends, join with
    Some l, _ -> return (B l :: [])
  | None, None -> code_command lmap switch_defs body
  | None, Some l ->
      let* rest = code_command lmap switch_defs body in
      (* For Late_moves: the held block is no value any more *)
      return (LIVE (live (get_ctx body)) :: LAB l :: rest)

(** The load at the entry of a method or a clause, and its body. A first
    block that would be given back here is held instead if the body
    stores a block next that can take it: see taken_by. Not the block
    of a closure that may be shared. A block of data that may be shared is
    tested: the body up to that store is made a second time, without a
    held block, for the path of a shared one: see load.
    entry: a label after the load, which a constructor jumps to with the
    values and without a block: nothing is held then.
    xtor: the constructor of the clause *)
and code_entry (lmap: label_map) (switch_defs: switch_defs_map)
    ?(borrowed=false) ?entry ?xtor (kind: kind) (unique: bool) (xs: ctx)
    (as_ctx: ctx) (body: checked_command) : code state =
  let* decs = declarations in
  let may_hold =
    xs <> [] && not borrowed && entry = None && (unique || kind = Data) in
  let next = if may_hold then taken_by decs kind ~unique xs body else None in
  let taker = match next with Some (taker, _) -> taker | None -> kind in
  let kept = Option.map snd next in
  let* shared =
    match kept with
      Some _ when not unique ->
        let* n = fresh_label in
        let* code = until (label n) (code_command lmap switch_defs body) in
        return (Some (label n, code))
    | _ -> return None in
  let* loads =
    load ~closure:(kind = Closure) ~unique ~borrowed ?hold:kept
      ?shared:(Option.map snd shared) xs as_ctx in
  let* () =
    match kept with
      Some kept ->
        (* A block that may be shared was written in full: a 0 where it
          has no value, and beside an int. A value in one block has its
          tag there. *)
        let zero =
          if unique then []
          else
            List.init (max 0 (Offset.fields_per_block - List.length xs))
              Fun.id @
            List.concat (List.mapi (fun i (_, ct) ->
              if is_ext_type ct then [Offset.fields_per_block - 1 - i] else []
            ) (take Offset.fields_per_block xs)) in
        hold { kind = taker; kept; cleared = not unique; zero
             ; tagged =
                 if List.length xs <= Offset.fields_per_block then xtor
                 else None
             ; join = Option.map fst shared }
    | None -> return () in
  let* body_code = code_command lmap switch_defs body in
  let* () = nothing_held in
  (* What comes in: the block, and the values beside it *)
  return (
    LIVE (fresh_location1 as_ctx :: live as_ctx) :: loads @
    (match entry with Some l -> LAB l :: [] | None -> []) @
    body_code)

and code_clauses (lmap: label_map) (switch_defs: switch_defs_map)
    (unique: bool) (tail_ctx: ctx)
    (branches: checked_branch list) (base_lab: int) (branch_idx: int) 
    : code list state =
  match branches with
    [] -> return []
  | branch :: rest ->
      let* clause = code_clause lmap switch_defs unique tail_ctx branch in
      let* rest_clauses =
        code_clauses lmap switch_defs unique tail_ctx rest base_lab
          (branch_idx + 1) in
      let labeled = 
        LAB ("lab" ^ string_of_int base_lab ^ "b" ^ string_of_int branch_idx) :: 
        clause in
      return (labeled :: rest_clauses)

(** The clauses of a match, each with the original_index of its constructor
    and the number of its arguments: see dispatch *)
and code_clauses_sparse (lmap: label_map) (switch_defs: switch_defs_map)
    ?(borrowed=false) (unique: bool) (tail_ctx: ctx) 
    (branches: checked_branch list)
    (get_original_index: Path.t -> int)
    : (int * int * code) list state =
  match branches with
    [] -> return []
  | branch :: rest ->
      let* clause =
        code_clause lmap switch_defs ~borrowed unique tail_ctx branch in
      let* rest_clauses =
        code_clauses_sparse lmap switch_defs ~borrowed unique tail_ctx rest
          get_original_index in
      return (
        (get_original_index branch.xtor, List.length branch.args, clause) ::
        rest_clauses)

(** Compile a method (branch of new/codata).
    captured_ctx: the context captured when creating the codata
    branch.args: arguments passed to this method
    branch.branch_ctx = captured_ctx @ args
    unique: the closure is linear, so its blocks are not shared *)
and code_method (lmap: label_map) (switch_defs: switch_defs_map)
    (unique: bool) (captured_ctx: ctx) 
    (branch: checked_branch) : code state =
  code_entry lmap switch_defs Closure unique captured_ctx branch.args
    branch.body

and code_methods (lmap: label_map) (switch_defs: switch_defs_map)
    (unique: bool) (captured_ctx: ctx)
    (branches: checked_branch list) (base_lab: int) (branch_idx: int) 
    : code list state =
  match branches with
    [] -> return []
  | branch :: rest ->
      let* method_code =
        code_method lmap switch_defs unique captured_ctx branch in
      let* rest_methods =
        code_methods lmap switch_defs unique captured_ctx rest base_lab
          (branch_idx + 1) in
      let labeled =
        LAB ("lab" ^ string_of_int base_lab ^ "b" ^ string_of_int branch_idx) ::
        method_code in
      return (labeled :: rest_methods)

(** Compile methods with sparse indexing based on original_index.
    Used for CNew when xtors may be filtered due to GADT instantiation.
    Each method is labeled with its xtor's original_index, not sequential index. *)
and code_methods_sparse (lmap: label_map) (switch_defs: switch_defs_map)
    (unique: bool) (captured_ctx: ctx) 
    (branches: checked_branch list) (base_lab: int)
    (get_original_index: Path.t -> int)
    : code list state =
  match branches with
    [] -> return []
  | branch :: rest ->
      let* method_code =
        code_method lmap switch_defs unique captured_ctx branch in
      let original_idx = get_original_index branch.xtor in
      let* rest_methods =
        code_methods_sparse lmap switch_defs unique captured_ctx rest
          base_lab get_original_index in
      let labeled = 
        LAB ("lab" ^ string_of_int base_lab ^ "b" ^ string_of_int original_idx) :: 
        method_code in
      return (labeled :: rest_methods)

(* ========================================================================= *)
(* Top-Level Compilation                                                     *)
(* ========================================================================= *)

(** Compile a definition, emitting direct-entry labels for switch-at-entry defs *)
let compile_def (lmap: label_map) (switch_defs: switch_defs_map) 
    (def_idx: int) (def: checked_definition) : code state =
  match def.body with
    (* A thunk has what it holds in place: see unwrap_thunk *)
    CSwitch { ctx; v; branches = [{ xtor; body; _ }]; _ } when is_thunk xtor ->
      let* rooted = meets_root def.body in
      let* body_code = code_command lmap switch_defs body in
      let* unwrap =
        unwrap_thunk ~rooted (symbol_location1 ctx v) (symbol_location2 ctx v)
      in
      with_aside (
        LIVE (live ctx) :: unwrap @
        LAB (direct_entry_label def_idx 0) :: body_code)
    (* Definition starts with CSwitch - emit direct-entry labels for each branch *)
  | CSwitch { ctx; v; dec; tail_ctx; branches; _ } ->
      let tag_reg = symbol_location2 ctx v in
      let block_reg = symbol_location1 ctx v in
      let* base_lab = fresh_label in
      let get_original_index xtor_path =
        match List.find_opt (fun (x: xtor) ->
          Path.equal x.name xtor_path
        ) dec.xtors with
          Some x -> x.original_index
        | None -> 0
      in
      (* The clauses. A constructor jumps to one only if the definition
        has no other parameter: see try_direct_branch *)
      let* unique = linear dec ~producer:true in
      let* clauses = 
        let rec compile_branches = function
            [] -> return []
          | branch :: rest ->
              let original_idx = get_original_index branch.xtor in
              let entry =
                if tail_ctx = [] then
                  Some (direct_entry_label def_idx original_idx)
                else None in
              let* clause =
                code_entry lmap switch_defs ?entry ~xtor:branch.xtor Data
                  unique branch.args tail_ctx branch.body in
              let* rest_branches = compile_branches rest in
              return (
                (original_idx, List.length branch.args, clause) :: rest_branches)
        in compile_branches branches
      in
      let* load = tag_code def.body branches block_reg tag_reg in
      with_aside (LIVE (live ctx) :: load @ dispatch tag_reg base_lab clauses)
  | _ ->
      (* Normal definition - just compile the body *)
      code_command lmap switch_defs def.body

let translate (lmap: label_map) (switch_defs: switch_defs_map) 
    (defs: checked_definition Path.tbl) : code list state =
  let def_list = Path.to_list defs in
  let rec compile_all = function
      [] -> return []
    | (path, def) :: rest ->
        let def_idx = label_index lmap path in
        let* code = compile_def lmap switch_defs def_idx def in
        let* rest_code = compile_all rest in
        return (code :: rest_code)
  in
  compile_all def_list

let assemble (start_label: int) (sections: code list) : code =
  let rec aux lab = function
      [] -> []
    | section :: rest ->
        (LAB ("lab" ^ string_of_int lab) :: section) @ aux (lab + 1) rest
  in
  aux start_label sections

(* Of the program compiled last: the definitions that Late_moves gave up
  on, whose moves are as written *)
let given_up = ref 0

(** Where a thread begins: Code.thread comes here with the address of its
    three lists of blocks in X0, and with a function of type int -o int:
    its block in X1, its code in X2, its argument in X3. The function is
    called as an Invoke calls it. Its continuation has no block, and the
    code at thread_end: the result comes there as an Axiom passes it. *)
let thread_entry : code =
  let x = Ident.fresh () in
  let k = Ident.fresh () in
  let args = [(k, cns (Ext Int)); (x, Prd (Ext Int))] in
  let lists = Register.heap in
  LAB "thread" ::
  MOVR (fresh_location1 args, Register.mk 1) ::
  MOVR (symbol_location2 args x, Register.mk 3) ::
  MOVI (symbol_location1 args k, 0L) ::
  ADR (symbol_location2 args k, "thread_end") ::
  LDR (Register.free, lists, Offset.address 1) ::
  LDR (Register.closures, lists, Offset.address 2) ::
  LDR (Register.heap, lists, Offset.address 0) ::
  BR Register.temp :: []

(** Whether the command starts a thread anywhere *)
let rec starts_thread (cmd: checked_command) : bool =
  (match cmd with
    CUnop { op = Common.External.Fork; _ } -> true
  | _ -> false)
  || List.exists starts_thread (inner cmd)

(** Main compilation entry point for checked definitions.
    atomic: the counts are changed as in a program with threads, also if
    it starts none: for tests. *)
let compile_checked ?(atomic=false) (decs: dec Path.tbl)
    (defs: checked_definition Path.tbl) : code * int =
  let lmap = make_label_map defs in
  let switch_defs = make_switch_defs_map defs in
  let num_defs = List.length (Path.to_list defs) in
  let threads =
    List.exists (fun (_, (def: checked_definition)) ->
      starts_thread def.body) (Path.to_list defs) in
  let sections =
    run_state (translate lmap switch_defs defs) num_defs decs
      (root_matches defs) (direct_methods defs) (atomic || threads) in
  (* The labels of the definitions, and of their clauses that a
    constructor jumps to: "lab" and a number below num_defs, then "d.." *)
  let entered (l: string) : bool =
    let name = String.sub l 3 (String.length l - 3) in
    match String.index_opt name 'd', int_of_string_opt name with
      Some _, _ -> true
    | None, Some n -> n < num_defs
    | None, None -> false in
  given_up := 0;
  let late (section: code) : code =
    try Aarch64.Late_moves.run ~entered section
    with Aarch64.Late_moves.Stuck _ ->
      incr given_up;
      Aarch64.Late_moves.plain section in
  let sections = List.map late sections in
  let main_args = match Path.to_list defs with
      [] -> 0
    | (_, def) :: _ -> List.length def.params
  in
  let code = assemble 0 sections in
  ((if threads then code @ thread_entry else code), main_args)

(** Main entry point: takes unchecked definitions, checks them, and compiles.
    This is the interface used by the pipeline. The declarations are those
    that the Axil check had: the code relies on its usages. *)
let compile ?atomic (decs: dec Path.tbl) (main: Axil.Terms.definition)
    (defs: Axil.Terms.definition Path.tbl) : code * int =
  if List.exists (fun (_, ct) -> is_float_type ct) main.term_params then
    failwith "main takes a float: its parameters are ints";
  let all_defs = Path.add main.path main defs in
  let checked_defs = check_definitions all_defs in
  compile_checked ?atomic decs checked_defs

(** Compile to assembly string *)
let compile_to_string (name: string) (decs: dec Path.tbl)
    (main: Axil.Terms.definition) (defs: Axil.Terms.definition Path.tbl)
    : string =
  let (code, arg_num) = compile decs main defs in
  Code.into_aarch64_routine name code arg_num
