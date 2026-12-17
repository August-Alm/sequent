(**
  module: Focused.Lift
  description: Joins become definitions.

  A join that Reduce left is code that several places jump to:

    def f(..) = .. join l(x) = s1; s2 ..

  It becomes a definition. The variables of f that s1 reads are further
  parameters, and each jump passes them:

    def f(..) = .. s2[jump l(r) := jump f.join0(r, ys)] ..
    def f.join0(x, ys) = s1

  A definition has no type parameters and is checked on its own. So a join
  stays in f, copied to its jumps, if a type in it has a variable: only the
  code around it gives that a meaning. So does one that has to do with the
  value of an alloc at an external type: Linearize boxes that value, and
  unboxes it where it is passed to a definition, which could then not put
  it back into its lack.
*)

open Common.Identifiers
open Common.External
open Common.Types
open Terms
open Types.FocusedBase
open Types.FocusedTypes

module Vars = Set.Make (struct
  type t = Ident.t
  let compare = Ident.compare
end)

(* The variables in sight with their types, in the order in which Linearize
  keeps them: a jump that passes them in that order moves nothing *)
type scope = (var * chiral_typ) list

type lifting =
  { owner: sym                    (* the definition that is worked on *)
  ; made: definition list ref     (* what was lifted out of it, last first *)
  ; count: int ref
  ; boxed: Vars.t                 (* the values that Linearize boxes *)
  }

(* The joins in sight: the definition each one is now, and the variables
  that a jump to it passes on top of its own *)
type labels = (sym * (sym * var list)) list

let rec closed (t: typ) : bool =
  match t with
    TVar _ | TMeta _ | Forall _ -> false
  | _ -> List.for_all closed (parts t)

(* The types that a command names itself *)
let types_of (cmd: command) : typ list =
  match cmd with
    Let (_, dec, _, _, _) | Switch (_, dec, _) | New (_, dec, _, _)
  | Invoke (_, dec, _, _) | Unfold (_, _, dec, _, _) -> dec.type_args
  | AxiomDest (ty, _, _) | NewDest (_, _, ty, _, _) | Alloc (_, _, ty, _)
  | Fill (_, _, ty, _) | Take (_, _, ty, _) | Put (_, _, ty, _)
  | Ret (ty, _) -> [ty]
  | Join (_, params, _, _) ->
      List.map (fun (_, ct) -> strip_chirality ct) params
  | Jump _ | Axiom _ | Lit _ | NewInt _ | Binop _ | Unop _ | Extern _ | If _
  | End -> []

let rec all_closed (cmd: command) : bool =
  List.for_all closed (types_of cmd)
  && List.for_all all_closed (Reduce.parts cmd)

(* The commands directly inside a command, each with what is bound there *)
let scopes (cmd: command) : (var list * command) list =
  let branch (_, _, tm_vars, body) = (tm_vars, body) in
  match cmd with
    Let (v, _, _, _, body) | Lit (_, v, body) | Binop (_, _, _, v, body)
  | Unop (_, _, v, body) | Extern (_, _, v, body) | Take (_, v, _, body) ->
      [([v], body)]
  | Alloc (v, d, _, body) -> [([v; d], body)]
  | Unfold (vars, _, _, _, body) -> [(vars, body)]
  | Fill (_, _, _, body) | Put (_, _, _, body) -> [([], body)]
  | Switch (_, _, branches) -> List.map branch branches
  | New (k, _, branches, cont) -> List.map branch branches @ [([k], cont)]
  | NewInt (_, k, v, branch, cont) | NewDest (k, v, _, branch, cont) ->
      [([v], branch); ([k], cont)]
  | Join (_, params, body, rest) -> [(List.map fst params, body); ([], rest)]
  | If (_, s1, s2) -> [([], s1); ([], s2)]
  | Invoke _ | Jump _ | Axiom _ | AxiomDest _ | Ret _ | End -> []

(* The variables that a command reads itself. A jump to a join also reads
  what the join does: extra. *)
let reads (extra: sym -> var list) (cmd: command) : var list =
  match cmd with
    Let (_, _, _, args, _) | Extern (_, args, _, _) -> args
  | Jump (label, args) -> args @ extra label
  | Invoke (v, _, _, args) -> v :: args
  | Switch (v, _, _) | Unop (_, v, _, _) | Unfold (_, v, _, _, _)
  | Take (v, _, _, _) | Ret (_, v) -> [v]
  | Axiom (_, v, k) | AxiomDest (_, v, k) | Fill (v, k, _, _)
  | Put (v, k, _, _) -> [v; k]
  | Binop (_, x, y, _, _) -> x :: operand_vars y
  | If (test, _, _) -> test_vars test
  | New _ | NewInt _ | NewDest _ | Lit _ | Alloc _ | Join _ | End -> []

let rec free (extra: sym -> var list) (cmd: command) : Vars.t =
  List.fold_left (fun acc (bound, part) ->
    Vars.union acc (Vars.diff (free extra part) (Vars.of_list bound))
  ) (Vars.of_list (reads extra cmd)) (scopes cmd)

(* The values that Linearize boxes: that of an alloc at an external type,
  and the first field of a lack of such a type. See Linearize.box_holes. *)
let rec boxed (cmd: command) : Vars.t =
  let lack (dec: dec) = match dec.type_args with
      Ext _ :: _ -> Path.equal dec.name Prim.lack_sym
    | _ -> false in
  let here = match cmd with
      Alloc (v, _, Ext _, _) -> [v]
    | Switch (_, dec, branches) | New (_, dec, branches, _) when lack dec ->
        List.filter_map (fun (_, _, tm_vars, _) ->
          match tm_vars with v :: _ -> Some v | [] -> None) branches
    | _ -> [] in
  List.fold_left (fun acc part -> Vars.union acc (boxed part))
    (Vars.of_list here) (Reduce.parts cmd)

(* Whether a jump to the join has one of the variables as an argument *)
let rec passes (vars: Vars.t) (label: sym) (cmd: command) : bool =
  match cmd with
    Jump (l, args) when Path.equal l label ->
      List.exists (fun v -> Vars.mem v vars) args
  | _ -> List.exists (passes vars label) (Reduce.parts cmd)

let rec lift (st: lifting) (labels: labels) (scope: scope) (cmd: command)
    : command =
  let go = lift st labels in
  let fields (dec: dec) (xtor: sym) (tm_vars: var list) : scope =
    match find_xtor dec xtor with
      Some x when List.length x.argument_types = List.length tm_vars ->
        List.combine tm_vars x.argument_types
    | _ -> failwith ("Lift: no fields of " ^ Path.name xtor)
  in
  let known label =
    List.find_map (fun (l, target) ->
      if Path.equal l label then Some target else None) labels in
  match cmd with
    Let (v, dec, xtor, args, body) ->
      Let (v, dec, xtor, args,
        go ((v, Prd (Sgn (dec.name, dec.type_args))) :: scope) body)
  | Switch (v, dec, branches) ->
      Switch (v, dec, List.map (fun (xtor, ty_vars, tm_vars, body) ->
        (xtor, ty_vars, tm_vars, go (fields dec xtor tm_vars @ scope) body)
      ) branches)
  (* A method has what it captures first, then its arguments *)
  | New (k, dec, branches, cont) ->
      New (k, dec, List.map (fun (xtor, ty_vars, tm_vars, body) ->
        (xtor, ty_vars, tm_vars, go (scope @ fields dec xtor tm_vars) body)
      ) branches,
        go ((k, Cns (Sgn (dec.name, dec.type_args))) :: scope) cont)
  | NewInt (t, k, v, branch, cont) ->
      NewInt (t, k, v, go (scope @ [(v, Prd (Ext t))]) branch,
        go ((k, Cns (Ext t)) :: scope) cont)
  | NewDest (k, d, ty, branch, cont) ->
      NewDest (k, d, ty, go (scope @ [(d, Prd (Dest ty))]) branch,
        go ((k, Cns (Dest ty)) :: scope) cont)
  | Lit (n, v, body) -> Lit (n, v, go ((v, Prd (Ext Int)) :: scope) body)
  | Binop (op, x, y, r, body) ->
      let (_, _, result) = binop_words op in
      Binop (op, x, y, r, go ((r, Prd (Ext result)) :: scope) body)
  | Unop (op, x, r, body) ->
      Unop (op, x, r, go ((r, Prd (Ext (snd (unop_words op)))) :: scope) body)
  | Extern (f, args, r, body) ->
      Extern (f, args, r, go ((r, Prd (Ext f.result)) :: scope) body)
  | If (test, s1, s2) -> If (test, go scope s1, go scope s2)
  | Alloc (v, d, ty, body) ->
      Alloc (v, d, ty, go ((d, Prd (Dest ty)) :: (v, Prd ty) :: scope) body)
  | Fill (d, v, ty, body) -> Fill (d, v, ty, go scope body)
  | Unfold (vars, d, dec, xtor, body) ->
      let dests = List.map (fun (v, ct) ->
        (v, Prd (Dest (strip_chirality ct)))) (fields dec xtor vars) in
      Unfold (vars, d, dec, xtor, go (dests @ scope) body)
  | Take (p, v, ty, body) -> Take (p, v, ty, go ((v, Prd ty) :: scope) body)
  | Put (p, v, ty, body) -> Put (p, v, ty, go scope body)
  | Jump (label, args) ->
      (match known label with
        Some (path, extra) -> Jump (path, args @ extra)
      | None -> cmd)
  | Join (label, params, body, rest) ->
      let extra l = match known l with Some (_, extra) -> extra | None -> [] in
      let needed =
        Vars.diff (free extra body) (Vars.of_list (List.map fst params)) in
      let outer = List.filter (fun (v, _) -> Vars.mem v needed) scope in
      let typed = params @ outer in
      let fits =
        Vars.cardinal needed = List.length outer
        && List.for_all (fun (_, ct) -> closed (strip_chirality ct)) typed
        && all_closed body
        && Vars.disjoint st.boxed needed
        && not (passes st.boxed label rest)
      in
      if fits then begin
        let path = Path.access st.owner ("join" ^ string_of_int !(st.count)) in
        incr st.count;
        let join = { path; term_params = typed; body = go typed body } in
        st.made := join :: !(st.made);
        lift st ((label, (path, List.map fst outer)) :: labels) scope rest
      end else
        go scope (Reduce.inline_join label params body rest)
  | Invoke _ | Axiom _ | AxiomDest _ | Ret _ | End -> cmd

(* A definition without joins, and the definitions that its joins are now *)
let lift_def (def: definition) : definition list =
  let st =
    { owner = def.path; made = ref []; count = ref 0; boxed = boxed def.body }
  in
  let body = lift st [] def.term_params def.body in
  { def with body } :: List.rev !(st.made)
