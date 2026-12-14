(**
  Tests of the module language (lib/modules) over the toy base language.
  Prints the tests that fail, and nothing if all pass.
*)

open Common.Identifiers
open Modules.Syntax
open Toy.Lang
open Toy.Mod

let failures = ref 0

let fail (name: string) (problem: string) =
  incr failures;
  Printf.printf "FAIL %s: %s\n" name problem

let contains (text: string) (part: string) : bool =
  let n = String.length part in
  let rec at i =
    i + n <= String.length text && (String.sub text i n = part || at (i + 1)) in
  at 0

let check (str: term structure) =
  Toy.Mod_typing.type_structure Toy.Env.empty str

(* What the reports say *)
let messages (reports: Common.Diagnostic.t list) : string =
  String.concat "; "
    (List.map (fun (d: Common.Diagnostic.t) -> d.message) reports)

let accept (name: string) (str: unit -> term structure) =
  match check (str ()) with
    _ -> ()
  | exception Error reports -> fail name (messages reports)

(* Rejected, with a message that contains the expected text *)
let reject (name: string) (expected: string) (str: unit -> term structure) =
  match check (str ()) with
    _ -> fail name "accepted"
  | exception Error reports ->
      if not (contains (messages reports) expected) then
        fail name (messages reports)

(* Builders *)

let id = Ident.mk
let path = Path.of_ident
let ( // ) = Path.access
let named (i: Ident.t) : ty = Named (path i)
let abstract = { kind = Opaque; manifest = None }
let alias (t: ty) = { kind = Opaque; manifest = Some t }
let enum (names: string list) = { kind = Enum names; manifest = None }
let const (result: ty) (body: exp) : term = { params = []; result; body }

(* sig type t; less: (t, t) -> int end *)
let ord () =
  let t = id "t" in
  Signature
    [ Type_sig (t, abstract)
    ; Value_sig (id "less", Fun ([named t; named t], Int)) ]

(* The example of modmod: an order on pairs from two orders *)
let lexicographic () =
  let int_order = id "IntOrder" in
  let lex = id "LexicographicOrder" in
  let pair = id "IntPairOrder" in
  let ord1 = id "Ord1" in
  let ord2 = id "Ord2" in
  let t1 = Named (path ord1 // "t") in
  let t2 = Named (path ord2 // "t") in
  [ Module_str (int_order, Structure
      [ Type_str (id "t", alias Int)
      ; Value_str (id "less",
          { params = [("x", Int); ("y", Int)]; result = Int; body = Local "x" })
      ])
  ; Module_str (lex, Functor (ord1, ord (), Functor (ord2, ord (), Structure
      [ Value_str (id "less",
          { params = [("p1", t1); ("p2", t2); ("q1", t1); ("q2", t2)]
          ; result = Int
          ; body = Call (Global (path ord1 // "less"), [Local "p1"; Local "q1"])
          })
      ])))
  ; Module_str (pair,
      Apply (Apply (Longident (path lex), Longident (path int_order)),
        Longident (path int_order)))
  ; Value_str (id "use", const Int
      (Call (Global (path pair // "less"), [Num 1; Num 2; Num 3; Num 4])))
  ]

(* even and odd call each other; between them is what `between` gives *)
let mutual (between: term definition list) () =
  let even = id "even" in
  let odd = id "odd" in
  let def other =
    { params = [("n", Int)]; result = Int
    ; body = Call (Global (path other), [Local "n"]) } in
  [ Value_str (even, def odd) ] @ between @ [ Value_str (odd, def even) ]

(* S = (struct type t = int; x: t = 1 end : sig type t; x: t end), and then
  what `rest` gives *)
let sealed (rest: Ident.t -> term definition list) () =
  let s = id "S" in
  let t = id "t" in
  let t' = id "t" in
  Module_str (s, Constraint
    (Structure [ Type_str (t, alias Int); Value_str (id "x", const (named t) (Num 1)) ],
     Signature [ Type_sig (t', abstract); Value_sig (id "x", named t') ]))
  :: rest s

(* (struct x: int = 1 end : sig <spec> end) *)
let ascribe (spec: specification list) () =
  [ Module_str (id "M", Constraint
      (Structure [ Value_str (id "x", const Int (Num 1)) ], Signature spec)) ]

(* (struct type t = int; x: t = 1 end : sig <spec t> end) *)
let ascribe_type (spec: Ident.t -> specification list) () =
  let t = id "t" in
  [ Module_str (id "M", Constraint
      (Structure
        [ Type_str (t, alias Int); Value_str (id "x", const (named t) (Num 1)) ],
       Signature (spec (id "t")))) ]

(* C = (struct enum color { red, green }; r: color = red end : <sig>), and
  then what `rest` gives *)
let colors ?(seal: (unit -> mod_type) option)
    (rest: Ident.t -> term definition list) () =
  let c = id "C" in
  let color = id "color" in
  let str = Structure
    [ Type_str (color, enum ["red"; "green"])
    ; Value_str (id "r", const (named color) (Con (path color // "red"))) ] in
  let modl = match seal with
      Some spec -> Constraint (str, spec ()) | None -> str in
  Module_str (c, modl) :: rest c

let color_sig (decl: type_decl) () = Signature [ Type_sig (id "color", decl) ]

(* F = functor (X: sig enum color { red, green } end) =>
     struct v: X.color = X.color.red end
   A = F(C); w: C.color = A.v *)
let enum_parameter (c: Ident.t) =
  let f = id "F" in
  let x = id "X" in
  let a = id "A" in
  let x_color = path x // "color" in
  [ Module_str (f, Functor (x, color_sig (enum ["red"; "green"]) (), Structure
      [ Value_str (id "v", const (Named x_color) (Con (x_color // "red"))) ]))
  ; Module_str (a, Apply (Longident (path f), Longident (path c)))
  ; Value_str (id "w", const (Named (path c // "color")) (Global (path a // "v")))
  ]

(* M = struct y: typeof(x) = 2; x: int = 1 end; z: int = M.y *)
let value_in_type () =
  let m = id "M" in
  let x = id "x" in
  [ Module_str (m, Structure
      [ Value_str (id "y", const (Typeof (path x)) (Num 2))
      ; Value_str (x, const Int (Num 1)) ])
  ; Value_str (id "z", const Int (Global (path m // "y")))
  ]

(* E = struct end
   F = functor (X: sig end) => struct enum t { a }; v: t = a end
   A = F(E); B = F(E); w: A.t = <from>.v *)
let generative (from: Ident.t -> Ident.t -> Ident.t) () =
  let e = id "E" in
  let f = id "F" in
  let a = id "A" in
  let b = id "B" in
  let t = id "t" in
  let apply = Apply (Longident (path f), Longident (path e)) in
  [ Module_str (e, Structure [])
  ; Module_str (f, Functor (id "X", Signature [], Structure
      [ Type_str (t, enum ["a"])
      ; Value_str (id "v", const (named t) (Con (path t // "a"))) ]))
  ; Module_str (a, apply)
  ; Module_str (b, apply)
  ; Value_str (id "w",
      const (Named (path a // "t")) (Global (path (from a b) // "v")))
  ]

(* The checked structure has the definitions as the base checker returns them *)
let typed_output () =
  match check (lexicographic ()) with
    (str, _) ->
      (match List.rev str with
        Value_str (_, { body_type = Int; _ }) :: _ -> ()
      | _ -> fail "typed output" "the last definition has no body type int")
  | exception Error reports -> fail "typed output" (messages reports)

(* Env.fold reaches M.x and M.y, and M.y has the type typeof(M.x) *)
let reachable_paths () =
  match check (value_in_type ()) with
    (_, sg) ->
      let env = Toy.Env.add_signature sg Toy.Env.empty in
      let found = Toy.Env.fold (fun p binding acc ->
        match binding with
          Toy.Env.Value (Typeof q) -> (Path.name p ^ ": typeof " ^ Path.name q) :: acc
        | Toy.Env.Value _ -> (Path.name p) :: acc
        | _ -> acc
      ) env [] in
      if List.sort compare found <> ["M.x"; "M.y: typeof M.x"; "z"] then
        fail "reachable paths" (String.concat ", " found)
  | exception Error reports -> fail "reachable paths" (messages reports)

(* Linked, each definition is under its path and mentions paths. A definition
  that is a copy shows as one. *)
let linked (name: string) (str: term structure) (expected: string list) =
  let show_type = function
      Named p -> Path.name p | Int -> "int" | Fun _ | Typeof _ -> "?" in
  let show_body = function
      Global p | Con p -> Path.name p | Num _ | Local _ | Call _ -> "?" in
  let copy (tm: term) = { tm with params = ("copy", Int) :: tm.params } in
  match Toy.Link.link ~place:subst_term ~copy str with
    { Toy.Link.types; values } ->
      let found =
        List.map (fun (p, decl) ->
          "type " ^ Path.name p ^
          (match decl.manifest with Some t -> " = " ^ show_type t | None -> "")
        ) types
        @ List.map (fun (p, (tm: term)) ->
            Path.name p ^ ": " ^ show_type tm.result ^ " = " ^ show_body tm.body
            ^ (if tm.params = [] then "" else " (copy)")
          ) values in
      if found <> expected then fail name (String.concat "; " found)
  | exception Error reports -> fail name (messages reports)

(* M = struct
     enum color { red }; type c = color; r: color = red
     N = struct s: color = r end
   end
   top: M.color = M.N.s *)
let linking () =
  let m = id "M" in
  let color = id "color" in
  let r = id "r" in
  linked "linking"
    [ Module_str (m, Structure
        [ Type_str (color, enum ["red"])
        ; Type_str (id "c", alias (named color))
        ; Value_str (r, const (named color) (Con (path color // "red")))
        ; Module_str (id "N", Structure
            [ Value_str (id "s", const (named color) (Global (path r))) ])
        ])
    ; Value_str (id "top",
        const (Named (path m // "color")) (Global (path m // "N" // "s")))
    ]
    [ "type M.color"
    ; "type M.c = M.color"
    ; "M.r: M.color = M.color.red"
    ; "M.N.s: M.color = M.r"
    ; "top: M.color = M.N.s" ]

(* M = (struct
     N = struct type t = int; s: t = 1 end
     A = N
     inside: A.t = A.s
   end : sig end)
   B = M.A
   top: B.t = B.s; through: M.A.t = M.A.s
   A sealed module is its implementation, and a module that is defined as a
   path is the module at that path *)
let linking_aliases () =
  let m = id "M" in
  let n = id "N" in
  let a = id "A" in
  let b = id "B" in
  let t = id "t" in
  let use (name: string) (modl: Path.t) =
    Value_str (id name, const (Named (modl // "t")) (Global (modl // "s"))) in
  linked "linking of aliases"
    [ Module_str (m, Constraint (Structure
        [ Module_str (n, Structure
            [ Type_str (t, alias Int)
            ; Value_str (id "s", const (named t) (Num 1)) ])
        ; Module_str (a, Longident (path n))
        ; use "inside" (path a)
        ], Signature []))
    ; Module_str (b, Longident (path m // "A"))
    ; use "top" (path b)
    ; use "through" (path m // "A")
    ]
    [ "type M.N.t = int"
    ; "M.N.s: M.N.t = ?"
    ; "M.inside: M.N.t = M.N.s"
    ; "top: M.N.t = M.N.s"
    ; "through: M.N.t = M.N.s" ]

(* E = struct n: int = 1 end; M = struct K = E end; P = M
   F = functor (X: sig n: int end) => struct
     enum t { a }; v: t = a; m: int = X.n
     G = functor (Y: sig end) => struct s: t = v end
   end
   A = F(E); B = F(P.K); C = A.G(E) *)
let functor_in_functor () =
  let e = id "E" in
  let m = id "M" in
  let p = id "P" in
  let f = id "F" in
  let x = id "X" in
  let a = id "A" in
  let t = id "t" in
  let v = id "v" in
  let apply (arg: Path.t) = Apply (Longident (path f), Longident arg) in
  [ Module_str (e, Structure [ Value_str (id "n", const Int (Num 1)) ])
  ; Module_str (m, Structure [ Module_str (id "K", Longident (path e)) ])
  ; Module_str (p, Longident (path m))
  ; Module_str (f, Functor (x, Signature [ Value_sig (id "n", Int) ], Structure
      [ Type_str (t, enum ["a"])
      ; Value_str (v, const (named t) (Con (path t // "a")))
      ; Value_str (id "m", const Int (Global (path x // "n")))
      ; Module_str (id "G", Functor (id "Y", Signature [], Structure
          [ Value_str (id "s", const (named t) (Global (path v))) ]))
      ]))
  ; Module_str (a, apply (path e))
  ; Module_str (id "B", apply (path p // "K"))
  ; Module_str (id "C", Apply (Longident (path a // "G"), Longident (path e)))
  ]

(* Each application lays out a copy of the body, with the module that the
  argument stands for in place of the parameter. The functor of A sees the
  members of A, not those of B. *)
let linking_functors () =
  linked "linking of functors" (functor_in_functor ())
    [ "type A.t"
    ; "type B.t"
    ; "E.n: int = ?"
    ; "A.v: A.t = A.t.a (copy)"
    ; "A.m: int = E.n (copy)"
    ; "B.v: B.t = B.t.a (copy)"
    ; "B.m: int = E.n (copy)"
    ; "C.s: A.t = A.v (copy)" ]

let () =
  accept "lexicographic order" lexicographic;
  typed_output ();

  accept "mutual recursion" (mutual []);
  reject "recursion across a module" "unbound value odd"
    (mutual [ Module_str (id "M", Structure []) ]);

  accept "sealed type" (sealed (fun s ->
    [ Value_str (id "y", const (Named (path s // "t")) (Global (path s // "x"))) ]));
  reject "sealed type is not its implementation" "declared type" (sealed (fun s ->
    [ Value_str (id "y", const Int (Global (path s // "x"))) ]));
  accept "strengthening" (sealed (fun s ->
    let n = id "N" in
    [ Module_str (n, Longident (path s))
    ; Value_str (id "y", const (Named (path s // "t")) (Global (path n // "x"))) ]));

  reject "missing component" "does not define it"
    (ascribe [ Value_sig (id "y", Int) ]);
  reject "value of another type" "the value x does not match"
    (ascribe [ Value_sig (id "x", Fun ([Int], Int)) ]);

  accept "specifications in any order" (ascribe_type (fun t ->
    [ Value_sig (id "x", named t); Type_sig (t, abstract) ]));
  accept "manifest specification" (ascribe_type (fun t ->
    [ Type_sig (t, alias Int); Value_sig (id "x", Int) ]));
  reject "another manifest type" "the type t does not match"
    (ascribe_type (fun t -> [ Type_sig (t, alias (Fun ([Int], Int))) ]));
  reject "unbound type in a specification" "unbound type u"
    (ascribe_type (fun _ -> [ Value_sig (id "x", named (id "u")) ]));
  reject "repeated specification" "repeated type name t"
    (ascribe_type (fun t -> [ Type_sig (t, abstract); Type_sig (id "t", abstract) ]));
  reject "kind of a manifest type" "kind mismatch in the definition of type t"
    (fun () -> [ Type_str (id "t", { kind = Enum ["a"]; manifest = Some Int }) ]);

  accept "enumeration" (colors (fun c ->
    let color = path c // "color" in
    [ Value_str (id "g", const (Named color) (Con (color // "green"))) ]));
  reject "abstract enumeration" "has no constructor"
    (colors ~seal:(color_sig abstract) (fun c ->
      [ Value_str (id "g", const (Named (path c // "color"))
          (Con (path c // "color" // "green"))) ]));
  reject "another enumeration" "the type color does not match"
    (colors ~seal:(color_sig (enum ["red"])) (fun _ -> []));
  reject "enumeration that is not int" "the type color does not match"
    (colors ~seal:(color_sig (alias Int)) (fun _ -> []));
  accept "enumeration of a parameter" (colors enum_parameter);

  accept "value in a type" value_in_type;
  reachable_paths ();
  linking ();
  linking_aliases ();
  accept "functor in a functor" functor_in_functor;
  linking_functors ();

  accept "one application" (generative (fun a _ -> a));
  reject "two applications" "declared type" (generative (fun _ b -> b));

  reject "repeated name" "repeated value name x" (fun () ->
    [ Value_str (id "x", const Int (Num 1)); Value_str (id "x", const Int (Num 2)) ]);
  accept "value and type of one name" (fun () ->
    [ Type_str (id "x", alias Int); Value_str (id "x", const Int (Num 1)) ]);

  reject "argument that is not a path" "path of a module" (fun () ->
    let f = id "F" in
    [ Module_str (f, Functor (id "X", Signature [], Structure []))
    ; Module_str (id "A", Apply (Longident (path f), Structure [])) ]);
  reject "argument that lacks a component" "does not define it" (fun () ->
    let f = id "F" in
    let e = id "E" in
    [ Module_str (f, Functor (id "X", ord (), Structure []))
    ; Module_str (e, Structure [])
    ; Module_str (id "A", Apply (Longident (path f), Longident (path e))) ]);

  accept "functor type" (fun () ->
    let x = id "X" in
    [ Module_str (id "F", Constraint
        (Functor (x, ord (), Longident (path x)),
         Functor_type (id "Y", ord (), ord ()))) ]);
  reject "functor that asks for more" "does not define it" (fun () ->
    [ Module_str (id "F", Constraint
        (Functor (id "X", ord (), Structure []),
         Functor_type (id "Y", Signature [], Signature []))) ]);

  if !failures > 0 then exit 1
