(**
  Test suite for the full compilation pipeline.
  
  This test file:
  1. Parses surface syntax strings using Lang.Parse
  2. Desugars to Melcore using Desugar
  3. Type-checks in Melcore using Melcore.Terms
  4. Encodes to Core using Encode
  5. Type-checks in Core using Core.Terms
  6. Runs Monomorphize to generate monomorphic definitions
  7. Focuses to Focused IR
  8. Type-checks in Focused using Focused.Terms
  9. Linearizes to Axil using Linearize
  10. Type-checks in Axil using Axil.Terms
  11. Compiles to Aarch64 assembly
  12. Evaluates using the Aarch64 abstract machine
  
  All test inputs contain a monomorphic "main" function that returns an int.
*)

open Common.Identifiers

module Pipe = Sequent.Pipeline
module MPrint = Melcore.Printing
module CPrint = Core.Printing
module FPrint = Focused.Printing
module APrint = Axil.Printing
module FTerms = Focused.Terms
module ATerms = Axil.Terms
module ACode = Aarch64.Code

(* Test harness *)
let test_count = ref 0
let pass_count = ref 0

(* ========================================================================= *)
(* Test Runner                                                               *)
(* ========================================================================= *)

let ( let* ) = Result.bind

(** Branch targets without a label. The abstract machine only notices one
    when it is taken; the linker rejects the program. *)
let undefined_labels (code: ACode.code) : string list =
  let defined =
    List.filter_map (function ACode.LAB l -> Some l | _ -> None) code in
  List.filter_map (function
      ACode.B l | ACode.BEQ l | ACode.BLT l | ACode.ADR (_, l)
        when l <> "cleanup" && not (List.mem l defined) -> Some l
    | _ -> None) code

(** The program of the earlier files and the source, in that order *)
let to_melcore (before: string list) (source: string) =
  Pipe.LangStage.files_to_melcore
    (List.mapi (fun i input -> (Printf.sprintf "file %d" (i + 1), input))
      (before @ [source]))

let run_test ?(trace=false) ?(print_asm=false) ?(before=[]) ~name ~expected
    (source: string) =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  print_endline "────────────────────────────────────────────────────────────────";
  
  List.iter (Printf.printf "Earlier file:\n%s\n\n") before;
  print_endline "Source:";
  Printf.printf "%s\n\n" source;
  
  let result =
    (* Stage 1: Parse and desugar *)
    let* program = to_melcore before source in
    print_endline "1. Parse + Desugar: OK";
    
    (* Stage 2: Melcore type-check *)
    let* (decs, typed_defs) = Pipe.MelcoreStage.type_check program in
    let typed_defs = Pipe.MelcoreStage.prune typed_defs in
    print_endline "2. Melcore type-check: OK";
    
    (* Stage 3: Normalize *)
    let norm_defs = Pipe.MelcoreStage.normalize typed_defs in
    print_endline "3. Normalize: OK";
    (* Debug: print normalized Melcore for main *)
    (match Path.find_opt (Path.of_string "main") norm_defs with
      Some main_def -> 
        Printf.printf "   Normalized main body: %s\n" (MPrint.typed_term_to_string main_def.Melcore.Terms.body)
    | None -> ());
    
    (* Stage 4: Encode to Core *)
    let* (types_ctx, core_defs) = Pipe.MelcoreStage.encode decs norm_defs in
    print_endline "4. Encode to Core: OK";
    (* Debug: print Core defs *)
    Path.to_list core_defs |> List.iter (fun (p, (def: Core.Terms.definition)) ->
      Printf.printf "   %s: %s\n" (Path.name p) (Core.Printing.command_to_string def.body)
    );
    
    (* Stage 5: Core type-check *)
    let* (types_ctx, core_defs) = Pipe.CoreStage.type_check types_ctx core_defs in
    print_endline "5. Core type-check: OK";
    
    (* Stage 6: Monomorphize *)
    let* mono_result = Pipe.CoreStage.monomorphize types_ctx core_defs in
    print_endline "6. Monomorphize: OK";
    Printf.printf "   Generated %d new declarations, %d definitions\n"
      (List.length mono_result.new_declarations)
      (List.length mono_result.definitions);
    (* Debug: print new declarations *)
    List.iter (fun dec ->
      Printf.printf "   New dec: %s\n" (Core.Printing.dec_to_string dec)
    ) mono_result.new_declarations;
    (* Debug: print mono main term_params *)
    Printf.printf "   Mono main term_params: [%s]\n"
      (String.concat "; " (List.map (fun (v, _ct) -> Ident.name v) mono_result.main.term_params));
    (* Debug: print mono main *)
    Printf.printf "   Mono main: %s\n" (Core.Printing.command_to_string mono_result.main.body);
    (* Debug: print mono definitions *)
    List.iter (fun (def: Core.Terms.definition) ->
      Printf.printf "   Mono %s: %s\n" (Path.name def.path) (Core.Printing.command_to_string def.body)
    ) mono_result.definitions;
    
    (* Stage 7: Focus *)
    let* (focused_decs, focused_main, focused_defs) = 
      Pipe.CoreStage.focus types_ctx mono_result in
    print_endline "7. Focus: OK";
    
    (* Print focused main *)
    print_endline "\nFocused main (before reduce):";
    Printf.printf "%s\n\n" (FPrint.command_to_string focused_main.body);

    (* Print focused defs for debugging *)
    let def_list = Path.to_list focused_defs in
    if List.length def_list > 0 then begin
      print_endline "Focused definitions (before reduce):";
      List.iter (fun (_, (def: FTerms.definition)) ->
        Printf.printf "  %s:\n%s\n\n" (Path.name def.path) (FPrint.command_to_string def.body)
      ) def_list
    end;

    (* Stage 7b: Reduce - inline single-use continuations *)
    let (reduced_main, reduced_defs) = 
      Pipe.FocusedStage.reduce focused_main focused_defs in
    print_endline "7b. Reduce: OK";

    (* Print reduced main *)
    print_endline "\nFocused main (after reduce):";
    Printf.printf "%s\n\n" (FPrint.command_to_string reduced_main.body);

    (* Print reduced defs for debugging *)
    let reduced_def_list = Path.to_list reduced_defs in
    if List.length reduced_def_list > 0 then begin
      print_endline "Focused definitions (after reduce):";
      List.iter (fun (_, (def: FTerms.definition)) ->
        Printf.printf "  %s:\n%s\n\n" (Path.name def.path) (FPrint.command_to_string def.body)
      ) reduced_def_list
    end;
    
    let* _ = Pipe.FocusedStage.type_check focused_decs reduced_main reduced_defs in
    print_endline "8. Focused type-check: OK";
    
    (* Stage 9: Linearize to Axil *)
    let* (axil_decs, axil_main, axil_defs) = 
      Pipe.AxilStage.linearize focused_decs reduced_main reduced_defs in
    print_endline "9. Linearize to Axil: OK";
    
    (* Print axil main *)
    print_endline "\nAxil main:";
    Printf.printf "%s\n\n" (APrint.command_to_string axil_main.body);

    (* Print axil defs for debugging *)
    let axil_def_list = Path.to_list axil_defs in
    if List.length axil_def_list > 0 then begin
      print_endline "Axil definitions:";
      List.iter (fun (_, (def: ATerms.definition)) ->
        Printf.printf "  %s:\n%s\n\n" (Path.name def.path) (APrint.command_to_string def.body)
      ) axil_def_list
    end;
    
    let* _ = Pipe.AxilStage.type_check axil_decs axil_main axil_defs in
    print_endline "10. Axil type-check: OK";
    
    (* Stage 11: Compile to Aarch64 *)
    let* (asm_code, _arg_count) = 
      Pipe.EmitStage.compile Pipe.EmitStage.AARCH64 axil_main axil_defs in
    print_endline "11. Compile to Aarch64: OK";
    let* () = match undefined_labels asm_code with
        [] -> Ok ()
      | labels -> Error ("undefined labels: " ^ String.concat ", " labels)
    in
    
    (* Print generated Aarch64 code *)
    if print_asm then begin
      print_endline "\nAarch64 code:";
      Printf.printf "%s\n\n" (ACode.Code.emit_all asm_code)
    end;
    
    (* Stage 12: Evaluate using Aarch64 semantics *)
    let* result = Pipe.EmitStage.eval ~trace ~max_steps:50000 asm_code in
    print_endline "12. Aarch64 eval: OK";
    
    Ok result
  in
  
  print_newline ();
  (match result with
    Ok actual ->
      Printf.printf "Result: %d\n" actual;
      if actual = expected then begin
        Printf.printf "PASS ✓ (expected %d)\n" expected;
        incr pass_count
      end else
        Printf.printf "FAIL ✗ (expected %d, got %d)\n" expected actual;
      
  | Error msg -> Printf.printf "FAIL ✗: %s\n" msg);
  print_newline ()

let contains (s: string) (sub: string) : bool =
  let n = String.length sub in
  let rec go i =
    i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

(** The source must be rejected, at the latest by the Axil type-check,
    with an error message that contains [expected]. *)
let run_reject_test ?(before=[]) ~name ~expected (source: string) =
  incr test_count;
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Test %d: %s\n" !test_count name;
  print_endline "────────────────────────────────────────────────────────────────";
  List.iter (Printf.printf "Earlier file:\n%s\n\n") before;
  print_endline "Source:";
  Printf.printf "%s\n\n" source;
  let result =
    let* program = to_melcore before source in
    let* (decs, typed_defs) = Pipe.MelcoreStage.type_check program in
    let typed_defs = Pipe.MelcoreStage.prune typed_defs in
    let norm_defs = Pipe.MelcoreStage.normalize typed_defs in
    let* (types_ctx, core_defs) = Pipe.MelcoreStage.encode decs norm_defs in
    let* (types_ctx, core_defs) = Pipe.CoreStage.type_check types_ctx core_defs in
    let* mono_result = Pipe.CoreStage.monomorphize types_ctx core_defs in
    let* (focused_decs, focused_main, focused_defs) =
      Pipe.CoreStage.focus types_ctx mono_result in
    let (reduced_main, reduced_defs) =
      Pipe.FocusedStage.reduce focused_main focused_defs in
    let* _ = Pipe.FocusedStage.type_check focused_decs reduced_main reduced_defs in
    let* (axil_decs, axil_main, axil_defs) =
      Pipe.AxilStage.linearize focused_decs reduced_main reduced_defs in
    let* _ = Pipe.AxilStage.type_check axil_decs axil_main axil_defs in
    Ok ()
  in
  (match result with
    Error msg when contains msg expected ->
      Printf.printf "PASS ✓ (rejected: %s)\n" msg;
      incr pass_count
  | Error msg ->
      Printf.printf "FAIL ✗ (expected an error containing \"%s\"): %s\n" expected msg
  | Ok () ->
      Printf.printf "FAIL ✗ (accepted, expected an error containing \"%s\")\n" expected);
  print_newline ()

(* ========================================================================= *)
(* Test Cases                                                                *)
(* ========================================================================= *)

let () =
  print_endline "\n╔══════════════════════════════════════════════════════════════╗";
  print_endline "║              FULL PIPELINE TEST SUITE                        ║";
  print_endline "╚══════════════════════════════════════════════════════════════╝\n";

  (* Test 1: Simple literal return *)
  run_test
    ~name:"Simple literal return"
    ~expected:42
    {|
let main: int = 42
    |};

  (* Test 2: Simple arithmetic *)
  run_test
    ~name:"Simple addition"
    ~expected:7
    {|
let main: int = 3 + 4
    |};

  (* Test 3: Nested arithmetic *)
  run_test
    ~name:"Nested arithmetic"
    ~expected:10
    {|
let main: int = (2 + 3) + (1 + 4)
    |};

  (* Test 4: Subtraction *)
  run_test
    ~name:"Subtraction"
    ~expected:5
    {|
let main: int = 10 - 5
    |};

  (* Test 5: Mixed arithmetic *)
  run_test
    ~name:"Mixed arithmetic"
    ~expected:8
    {|
let main: int = (10 + 5) - 7
    |};

  (* Test 6: Ifz - zero case *)
  run_test
    ~name:"Ifz zero case"
    ~expected:1
    {|
let main: int = ifz(0) then 1 else 2
    |};

  (* Test 7: Ifz - nonzero case *)
  run_test
    ~name:"Ifz nonzero case"
    ~expected:2
    {|
let main: int = ifz(5) then 1 else 2
    |};

  (* Test 8: Let binding *)
  run_test
    ~name:"Let binding"
    ~expected:10
    {|
let main: int =
  let x = 4 in
  let y: int = 6 in
  x + y
    |};

  (* Test 9: Function application *)
  run_test
    ~name:"Function application"
    ~expected:15
    {|
let double(x: int): int = x + x

let apply(h: (int -> int) -> int): int = h(double)

let add3(x: int)(y: int)(z: int): int = x + y + z

let main: int =
  let f = add3(1) in
  apply(fun(g: int -> int) => g(2)) + f(2)(3) + double(2) + 1
    |};

  (* Test 10: Recursive function - simple countdown *)
  run_test
    ~name:"Recursive countdown"
    ~expected:0
    {|
let countdown(n: int): int =
  ifz(n) then 0 else countdown(n - 1)

let main: int = countdown(5)
    |};

  (* Test 11: Recursive sum *)
  run_test
    ~print_asm:true
    ~name:"Recursive sum"
    ~expected:15
    {|
let sum(n: int): int =
  ifz(n) then 0 else n + sum(n - 1)

let main: int = sum(5)
    |};

  (* Test 12: Simple data type - bool *)
  run_test
    ~name:"Bool data type"
    ~expected:1
    {|
data bool: type where
  { true: bool
  ; false: bool
  }

let bool_to_int(b: bool): int =
  match b with
  { true => 1
  ; false => 0
  }

let main: int = bool_to_int(true)
    |};

  (* Test 13: Bool negation *)
  run_test
    ~name:"Bool negation"
    ~expected:0
    {|
data bool: type where
  { true: bool
  ; false: bool
  }

let not(b: bool): bool =
  match b with
  { true => false
  ; false => true
  }

let bool_to_int(b: bool): int =
  match b with
  { true => 1
  ; false => 0
  }

let main: int = bool_to_int(not(true))
    |};

  (* Test 14: Option type - none case *)
  run_test
    ~name:"Option none"
    ~expected:0
    {|
data option: type -> type where
  { none: {a: type} option(a)
  ; some: {a: type} a -> option(a)
  }

let get_or_zero(opt: option(int)): int =
  match opt with
  { none{_} => 0
  ; some{_}(x) => x
  }

let main: int = get_or_zero(none{int})
    |};

  (* Test 15: Option type - some case *)
  run_test
    ~name:"Option some"
    ~expected:42
    {|
data option: type -> type where
  { none: {a: type} option(a)
  ; some: {a: type} a -> option(a)
  }

let get_or_zero(opt: option(int)): int =
  match opt with
  { none{_} => 0
  ; some{_}(x) => x
  }

let main: int = get_or_zero(some{int}(42))
    |};

  (* Test 16: Pair type *)
  run_test
    ~name:"Pair type"
    ~expected:6
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let fst{a}{b}(p: pair(a)(b)): a =
  match p with
  { mk_pair{_}{_}(x)(y) => x
  }

let snd{a}{b}(p: pair(a)(b)): b =
  match p with
  { mk_pair{_}{_}(x)(y) => y
  }

let main: int =
  let p = mk_pair{int}{int}(1)(2) in
  let q = mk_pair{int}{int}(3)(5) in
  fst{int}{int}(p) + snd{int}{int}(q)
    |};
  
  (* Test 17: Fibonacci *)
  run_test
    ~name:"Fibonacci"
    ~expected:5
    {|
let fib(n: int): int =
  ifz(n) then 0 else ifz(n - 1) then 1
  else fib(n - 1) + fib(n - 2)

let main: int = fib(5)
    |};


  (* Test 18: Optimized closures *)
  run_test
    ~name:"Optimized closures"
    ~expected:42
    {|
let main: int =
  let a = 41 in
  let f = fun(x: int) => x + 1 in
  f(a)
    |};

  (* Test 19: Higher rank polymorphism *)
  run_test
    ~name:"Higher-rank polymorphism"
    ~expected:5
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data enum: type where
  { A: enum
  ; B: enum
  }

let map_mk_tuple{a}{b}(f: {c} c -> c)(x: a)(y: b): tuple(a)(b) =
  mk_tuple{a}{b}(f{a}(x))(f{b}(y))

let forward{a}{b}(f: {c} c -> c)(x: a)(y: b): tuple(a)(b) =
  map_mk_tuple{a}{b}(f)(x)(y)

let id{a}(x: a): a = x

let main: int =
  let t = forward{int}{enum}(id)(5)(B) in
  match t with
  { mk_tuple{_}{_}(x)(y) =>
      match y with
      { A => 0
      ; B => x
      }
  }
    |};

  (* Test 20: Higher rank polymorphism with anonymous *)
  run_test
    ~name:"Higher-rank polymorphism with anonymous"
    ~expected:5
    {|
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

data enum: type where
  { A: enum
  ; B: enum
  }

let map_mk_tuple{a}{b}(f: {c} c -> c)(x: a)(y: b): tuple(a)(b) =
  mk_tuple{a}{b}(f{a}(x))(f{b}(y))

let twice(g: {c} c -> c)(x: int): int = g{int}(g{int}(x))

let id{a}(x: a): a = x

let main: int =
  let f = fun{c}(z: c) => z in
  let t = map_mk_tuple{int}{enum}(f)(5)(B) in
  match t with
  { mk_tuple{_}{_}(x)(y) =>
      match y with
      { A => 0
      ; B => twice(id)(twice(fun{c}(w: c) => w)(x))
      }
  }
    |};

  (* Test 21: Complex types *)
  run_test
    ~name:"Complex types with multiple features"
    ~expected:10
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

code stream: type -> type where
  { state: {a} stream(a) -> a
  ; next: {a} stream(a) -> option(stream(a))
  }

code algebra: type -> type -> type where
  { nil: {b}{c} algebra(b)(c) -> c
  ; cons: {b}{c} algebra(b)(c) -> b -> c -> c
  }

code foldable: type -> type where
  { fold: {d}{r} foldable(d) -> algebra(d)(r) -> r
  }

let ints_from(i: int): stream(int) =
  new { state => i
      ; next => some{stream(int)}(ints_from(i + 1))
      }

let nats: stream(int) = ints_from(0)

let take{e}(s: stream(e))(n: int): foldable(e) =
  new foldable(e)
  { fold{e}{t}(alg) =>
      ifz(n) then
        nil{e}{t}(alg)
      else
        match next{e}(s) with
        { none{_} => nil{e}{t}(alg)
        ; some{_}(s') =>
            let rest = take{e}(s')(n - 1) in
            let folded_rest = fold{e}{t}(rest)(alg) in
            cons{e}{t}(alg)(state{e}(s))(folded_rest)
        }
  }

let sum(l: foldable(int)): int =
  let alg =
    new algebra(int)(int)
    { nil => 0
    ; cons(h)(t) => h + t
    } in
  fold{int}{int}(l)(alg)

let main: int =
  let tetractys = take{int}(nats)(5) in
  sum(tetractys)
    |};

  (* Test 22: Data kind (vectors) *)
  run_test
    ~name:"Data kind (vectors)"
    ~expected:3
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let length{a}{k: nat}(v: vec(a)(k)): int =
  match v with
  { nil{_} => 0
  ; cons{_}{n}(x)(xs) => 1 + length{a}{n}(xs)
  }

let first{a}{k: nat}(v: vec(a)(succ(k))): a =
  match v with
  { cons{_}{_}(x)(xs) => x
  }

let never_used{a}{k: nat}(v: vec(a)(k)): vec(a)(k) = v

let main: int =
  let v0 = cons{int}{zero}(0)(nil{int}) in
  let v1 = cons{int}{succ(zero)}(1)(v0) in
  let v2 = cons{int}{succ(succ(zero))}(2)(v1) in
  length{int}{succ(succ(succ(zero)))}(v2) + first{int}{succ(succ(zero))}(v2) - 2
    |};

  (* Test 23: List length *)
  run_test
    ~name:"List length (for comparison with vectors)"
    ~expected:3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let length{a}(xs: list(a)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(xs) => 1 + length{a}(xs)
  }

let main: int =
  let l0 = cons{int}(0)(nil{int}) in
  let l1 = cons{int}(1)(l0) in
  let l2 = cons{int}(2)(l1) in
  length{int}(l2)
  |};

  (* Test 24: GADT codata *)
  run_test
    ~name:"GADT codata (streams of even/odd numbers)"
    ~expected:8
    {|
data message: type where
  { hello: message
  ; this_is_your_key: int -> message
  }

data socket_state: type where
  { raw: socket_state
  ; bound: socket_state
  ; live: socket_state
  }

code socket: socket_state -> type where
  { bind: socket(raw) -> int -> socket(bound)
  ; connect: socket(bound) -> socket(live)
  ; send: socket(live) -> message -> unit
  ; receive: socket(live) -> message
  ; close: socket(live) -> unit
  }

let main: int =
  let s =
    new socket(raw)
    { bind(port) =>
        new
        { connect =>
            new
            { send(msg) => ()
            ; receive => this_is_your_key(8)
            ; close => ()
            }
        }
    }
  in
  let answer = receive(connect(bind(s)(8080))) in
  match answer with
  { hello => 0
  ; this_is_your_key(k) => k
  }
    |};

  (* Test 25: Singleton types *)
  run_test
    ~name:"Singleton types"
    ~expected:3
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data single_nat: nat -> type where
  { single_zero: single_nat(zero)
  ; single_succ: {n: nat} single_nat(n) -> single_nat(succ(n))
  }

let to_nat{n: nat}(k: single_nat(n)): nat =
  match k with
  { single_zero => zero
  ; single_succ{m}(k') => succ(to_nat{m}(k'))
  }

let to_int{n: nat}(k: single_nat(n)): int =
  match k with
  { single_zero => 0
  ; single_succ{m}(k') => 1 + to_int{m}(k')
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let replicate{a}{n: nat}(x: a)(k: single_nat(n)): vec(a)(n) =
  let y = x in
  match k with
  { single_zero => nil{a}
  ; single_succ{m}(k') => cons{a}{m}(y)(replicate{a}{m}(y)(k'))
  }

--- The type of the match depends on n, so the let needs its annotation.
let length{a}{n: nat}(v: vec(a)(n)): single_nat(n) =
  let len: single_nat(n) =
    match v with
    { nil{_} => single_zero
    ; cons{_}{m}(x)(xs) => single_succ{m}(length{a}{m}(xs))
    } in
  len

--- Checking this compiles; note irrelevant match not needed.
let head{a}{n: nat}(v: vec(a)(succ(n))): a =
  match v with
  { cons{_}{k}(x)(xs) => x
  }

let main: int =
  let n3_single =
    single_succ{succ(succ(zero))}
      (single_succ{succ(zero)}
        (single_succ{zero}(single_zero))) in
  let v = replicate{int}{succ(succ(succ(zero)))}(42)(n3_single) in
  let l = length{int}{succ(succ(succ(zero)))}(v) in
  let h = head{int}{succ(succ(zero))}(v) in
  to_int{succ(succ(succ(zero)))}(l)
  |};

  (* Test 26: Tree lookup *)
  run_test
    ~name:"Tree lookup with optimized closures"
    ~expected:10
    {|
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

let create(i: int)(n: int): tree =
  ifz(i / n) then
    let t = create(i + 1)(n) in
    node(t)(t)
  else
    leaf(n)

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(create(0)(10))
    |};

  (* Test 27: Recursively defined stream *)
  run_test
    ~name:"Recursively defined stream"
    ~expected:10
    {|
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

code stream: type -> type where
  { state: {a} stream(a) -> a
  ; next: {a} stream(a) -> option(stream(a))
  }

let repeat(x: int): stream(int) =
  new stream(int)
  { state => x
  ; next => some{stream(int)}(repeat(x))
  }

let item{a}(n: int)(s: stream(a)): option(a) =
  ifz(n) then
    some{a}(state{a}(s))
  else
    match next{a}(s) with
    { none{_} => none{a}
    ; some{_}(s') => item{a}(n - 1)(s')
    }

let main: int =
  let tens = repeat(10) in
  match item{int}(13)(tens) with
  { none{_} => 0
  ; some{_}(x) => x
  }
    |};

  (* Test 28: Destinations parsing *)
  run_test
    ~name: "Destinations parsing"
    ~expected: 3
    {|
let test_alloc{a}(): lack(a)(dest(a)) =
  alloc{a}()

let test_fill(d: dest(int))(v: int): unit =
  fill(d)(v)

let test_finalize(x: lack(int)(unit)): int =
  finalize(x)

let main: int =
  3
    |};

  (* Test 29: Destination-passing list map *)
  run_test
    ~name: "Destination-passing list map"
    ~expected: 9
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let map_dsp{a}{b}(f: a -> b)(xs: list(a))(ds: dest(list(b))): unit =
  match xs with
  { nil{_} => fill(ds)(nil{b})
  ; cons{_}(x)(xs) =>
      let (d, ds) = ds @ cons{b} in
      let _ = fill(d)(f(x)) in
      map_dsp{a}{b}(f)(xs)(ds)
  }

let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
  let init = alloc{list(b)}() in
  let r = update init with { (ds) => map_dsp{a}{b}(f)(xs)(ds) } in
  finalize(r)

let foldl{a}{b}(f: b -> a -> a)(init: a)(ys: list(b)): a =
  match ys with
  { nil{b} => init
  ; cons{b}(y)(ys) => foldl{a}{b}(f)(f(y)(init))(ys)
  }

let xs(n: int): list(int) =
  cons{int}(n)(cons{int}(n)(nil{int}))

let main: int =
  let xs = xs(2) in
  let f = fun(x: int) => x + 1 in
  let ys = map{int}{int}(f)(xs) in
  let g = fun(i: int)(y: int) => i * y in
  foldl{int}{int}(g)(1)(ys)
|};

  (* Test 30: Simple DSP test - check list structure *)
  run_test
    ~name: "DSP list second element"
    ~expected: 3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let map_dsp{a}{b}(f: a -> b)(xs: list(a))(ds: dest(list(b))): unit =
  match xs with
  { nil{_} => fill(ds)(nil{b})
  ; cons{_}(x)(xs) =>
      let (d, ds) = ds @ cons{b} in
      let _ = fill(d)(f(x)) in
      map_dsp{a}{b}(f)(xs)(ds)
  }

let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
  let init = alloc{list(b)}() in
  let r = update init with { (ds) => map_dsp{a}{b}(f)(xs)(ds) } in
  finalize(r)

let xs(n: int): list(int) =
  cons{int}(n)(cons{int}(n)(nil{int}))

let main: int =
  let xs = xs(2) in
  let f = fun(x: int) => x + 1 in
  let ys = map{int}{int}(f)(xs) in
  match ys with
  { nil{_} => 0
  ; cons{_}(x)(xs) =>
      match xs with
      { nil{_} => 100
      ; cons{_}(y)(ys) => y
      }
  }
|};

  (* Test 31: DSP build two-element list directly *)
  run_test
    ~name: "DSP direct two-element list"
    ~expected: 2
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let build_two{a}(x: a)(y: a)(ds: dest(list(a))): unit =
  let (d1, ds1) = ds @ cons{a} in
  let _ = fill(d1)(x) in
  let (d2, ds2) = ds1 @ cons{a} in
  let _ = fill(d2)(y) in
  fill(ds2)(nil{a})

let make_two{a}(x: a)(y: a): list(a) =
  let init = alloc{list(a)}() in
  let r = update init with { (ds) => build_two{a}(x)(y)(ds) } in
  finalize(r)

let main: int =
  let xs = make_two{int}(1)(2) in
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(xs) =>
      match xs with
      { nil{_} => 100
      ; cons{_}(y)(ys) => y
      }
  }
|};
  
  (* Test 32: Tree lookup without DSP - passes *)
  run_test
    ~name: "Tree lookup no DSP"
    ~expected: 5
    {|
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(leaf(5))
  |};

  (* Test 33: Simple unfold at root - tests CUnfold alone *)
  run_test
    ~name: "Simple unfold DSP"
    ~expected: 42
    {|
data pair: type where
  { mkpair: int -> int -> pair
  }

let build_pair_dsp(x: int)(y: int)(d: dest(pair)): unit =
  let (d1, d2) = d @ mkpair in
  let _ = fill(d1)(x) in
  fill(d2)(y)

let make_pair(x: int)(y: int): pair =
  let init = alloc{pair}() in
  let r = update init with { (d) => build_pair_dsp(x)(y)(d) } in
  finalize(r)

let main: int =
  match make_pair(42)(10) with
  { mkpair(a)(_) => a
  }
  |};

  (* Test 34: Unfold with two-constructor type - tests tag dispatch *)
  run_test
    ~name: "Unfold two-ctor DSP"
    ~expected: 5
    {|
data maybe: type -> type where
  { nothing: {a} maybe(a)
  ; just: {a} a -> maybe(a)
  }

let make_just_dsp{a}(x: a)(d: dest(maybe(a))): unit =
  let (d1) = d @ just{a} in
  fill(d1)(x)

let make_just{a}(x: a): maybe(a) =
  let init = alloc{maybe(a)}() in
  let r = update init with { (d) => make_just_dsp{a}(x)(d) } in
  finalize(r)

let main: int =
  match make_just{int}(5) with
  { nothing{_} => 0
  ; just{_}(x) => x
  }
  |};

  (* Test 35: Tree lookup with DSP *)
  run_test
    ~name: "Tree DSP recursive"
    ~expected: 5
    {|
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

let create_dsp(i: int)(n: int)(d: dest(tree)): unit =
  ifz(i / n) then
    let (dl, dr) = d @ node in
    let _ = create_dsp(i + 1)(n)(dl) in
    create_dsp(i + 1)(n)(dr)
  else
    fill(d)(leaf(n))

let create(i: int)(n: int): tree =
  let init = alloc{tree}() in
  let r = update init with { (d) => create_dsp(i)(n)(d) } in
  finalize(r)  

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(create(0)(5))
  |};

  (* Test 36: Difference lists*)
  run_test
    ~name: "Difference lists"
    ~expected: 3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

data lin dlist: type -> type where
  { mk: {a} lack(list(a))(dest(list(a))) -> dlist(a)
  }

let mk_empty{a}(_: unit): dlist(a) =
  mk{a}(alloc{list(a)}())

let to_list{a}(xs: dlist(a)): list(a) =
  match xs with
  { mk{a}(z) => finalize(update z with { (d) => fill(d)(nil{a}) })
  }

let append{a}(x: a)(xs: dlist(a)): dlist(a) =
  match xs with
  { mk{a}(z) =>
      let w = update z with
        { (ds) =>
            let (d, ds) = ds @ cons{a} in
            let _ = fill(d)(x) in ds
        }
      in mk{a}(w)
  }

let concat{a}(xs: dlist(a))(ys: dlist(a)): dlist(a) =
  match xs with
  { mk{a}(z) =>
      match ys with
      { mk{a}(w) => mk{a}(compose(z)(w))
      }
  }

let main: int =
  let xs = append{int}(3)(mk_empty{int}()) in
  let ys = append{int}(2)(mk_empty{int}()) in
  let zs = to_list{int}(concat{int}(xs)(ys)) in
  match zs with
  { nil{_} => 0
  ; cons{_}(z)(_) => z
  }
    |};

  (* Test 37: Type synonyms *)
  run_test
    ~name: "Type synonyms"
    ~expected: 3
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

type dlist(a: type) = lack(list(a))(dest(list(a)))

let mk_empty{a}(_: unit): dlist(a) =
  alloc{list(a)}()

let append{a}(x: a)(xs: dlist(a)): dlist(a) =
  update xs with { (ds) =>
    let (d, ds) = ds @ cons{a} in
    let _ = fill(d)(x) in ds
  }

let concat{a}(xs: dlist(a))(ys: dlist(a)): dlist(a) =
  compose(xs)(ys)

let to_list{a}(xs: dlist(a)): list(a) =
  finalize(update xs with { (d) => fill(d)(nil{a}) })

let main: int =
  let xs = append{int}(3)(mk_empty{int}()) in
  let ys = append{int}(2)(mk_empty{int}()) in
  let zs = to_list{int}(concat{int}(xs)(ys)) in
  match zs with
  { nil{_} => 0
  ; cons{_}(z)(_) => z
  }
    |};

  (* Test 38: Tree lookup with queues *)
  run_test
    ~name: "Tree lookup with queues"
    ~expected: 3
    {|
--- Option type
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

--- Tuple type
data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

--- Lists and difference lists.
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

type dlist(a: type) = lack(list(a))(dest(list(a)))

let mk_empty{lin a}(_: unit): dlist(a) =
  alloc{list(a)}()

let append{lin a}(x: a)(xs: dlist(a)): dlist(a) =
  update xs with { (ds) =>
    let (d, ds) = ds @ cons{a} in
    let _ = fill(d)(x) in ds
  }

let concat{lin a}(xs: dlist(a))(ys: dlist(a)): dlist(a) =
  compose(xs)(ys)

let to_list{lin a}(xs: dlist(a)): list(a) =
  finalize(update xs with { (d) => fill(d)(nil{a}) })

--- Functional (Hood-Melville) queue type.
data lin queue: type -> type where
  { mk_queue: {a} list(a) -> dlist(a) -> queue(a)
  }

let singleton{lin a}(x: a): queue(a) =
  mk_queue{a}(cons{a}(x)(nil{a}))(mk_empty{a}())

let enqueue{lin a}(y: a)(q: queue(a)): queue(a) =
  match q with
  { mk_queue{_}(xs)(ys) =>
      mk_queue{a}(xs)(append{a}(y)(ys))
  }

let dequeue{lin a}(q: queue(a)): option(tuple(a)(queue(a))) =
  match q with
  { mk_queue{_}(xs)(ys) =>
      match xs with
      { nil{_} =>
          match to_list{a}(ys) with
          { nil{_} => none{tuple(a)(queue(a))}
          ; cons{_}(x)(xs) =>
              let q = mk_queue{a}(xs)(mk_empty{a}()) in
              let t = mk_tuple{a}{queue(a)}(x)(q) in
              some{tuple(a)(queue(a))}(t)
          }
      ; cons{_}(x)(xs) =>
          let q = mk_queue{a}(xs)(ys) in
          let t = mk_tuple{a}{queue(a)}(x)(q) in
          some{tuple(a)(queue(a))}(t)
      }
  }

--- Binary tree type.
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

--- Work item: (depth, destination to fill)
type work_item = tuple(int)(dest(tree))

let mk_work_item(i: int)(d: dest(tree)): work_item =
  mk_tuple{int}{dest(tree)}(i)(d)

--- Process a queue of work items, filling destinations breadth-first.
--- This is tail-recursive: no call stack growth.
let process(q: queue(tuple(int)(dest(tree))))(n: int): unit =
  match dequeue{tuple(int)(dest(tree))}(q) with
  { none{_} => ()
  ; some{_}(result) =>
      match result with
      { mk_tuple{_}{_}(item)(q') =>
          match item with
          { mk_tuple{_}{_}(i)(d) =>
              ifz(i / n) then
                let (dl, dr) = d @ node in
                let q1 = enqueue{tuple(int)(dest(tree))}(mk_work_item(i + 1)(dl))(q') in
                let q2 = enqueue{tuple(int)(dest(tree))}(mk_work_item(i + 1)(dr))(q1) in
                process(q2)(n)
              else
                let _ = fill(d)(leaf(n)) in
                process(q')(n)
          }
      }
  }

let create_bfs(i: int)(n: int)(d: dest(tree)): unit =
  let q = singleton{tuple(int)(dest(tree))}(mk_tuple{int}{dest(tree)}(i)(d)) in
  process(q)(n)

let create(i: int)(n: int): tree =
  let init = alloc{tree}() in
  let r = update init with { (d) => create_bfs(i)(n)(d) } in
  finalize(r)  

let lookup(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(_) => lookup(l)
  }

let main: int =
  lookup(create(0)(3))
    |};

  (* Test 39: Tree built through a linear stream of destinations.
     The sum tells the intended tree (12) from a single leaf (3). *)
  run_test
    ~name: "Tree with linear stream"
    ~expected: 12
    {|
data tree: type where
  { leaf: int -> tree
  ; node: tree -> tree -> tree
  }

data option: type -> type where
  { some: {a} a -> option(a)
  ; none: {a} option(a)
  }

data tuple: type -> type -> type where
  { mk_tuple: {a}{b} a -> b -> tuple(a)(b)
  }

code lin stream: type where
  { uncons: stream -> tuple(dest(tree))(option(stream))
  }

let singleton(d: dest(tree)): stream =
  new stream
  { uncons => mk_tuple{dest(tree)}{option(stream)}(d)(none{stream})
  }

let append(d: dest(tree))(ds: stream): stream =
  new stream
  { uncons => mk_tuple{dest(tree)}{option(stream)}(d)(some{stream}(ds))
  }

let iter(f: dest(tree) -> unit)(ds: stream): unit =
  match uncons(ds) with
  { mk_tuple{_}{_}(d)(rest) =>
      let _ = f(d) in
      match rest with
      { some{_}(ds) => iter(f)(ds)
      ; none{_} => ()
      }
  }

let create_dps(i: int)(n: int)(ds: stream): unit =
  ifz(i / n) then
    match uncons(ds) with
    { mk_tuple{_}{_}(d)(rest) =>
        let (dl, dr) = d @ node in
        match rest with
        { some{_}(ds) => create_dps(i + 1)(n)(append(dl)(append(dr)(ds)))
        ; none{_} => create_dps(i + 1)(n)(append(dl)(singleton(dr)))
        }
    }
  else
    let v = leaf(n) in
    iter(fun d => fill(d)(v))(ds)

let create(i: int)(n: int): tree =
  let r =
    update alloc{tree}() with
    { (d) => create_dps(i)(n)(singleton(d))
    }
  in finalize(r)

let sum(t: tree): int =
  match t with
  { leaf(v) => v
  ; node(l)(r) => sum(l) + sum(r)
  }

let main: int =
  sum(create(0)(3))
    |};

  (* Test 40: Destination filled twice *)
  run_reject_test
    ~name: "Reject: destination used twice"
    ~expected: "used more than once"
    {|
let fill_twice(d: dest(int)): unit =
  let _ = fill(d)(1) in
  fill(d)(2)

let main: int = 0
    |};

  (* Test 41: Destination dropped *)
  run_reject_test
    ~name: "Reject: destination never used"
    ~expected: "never used"
    {|
let ignore(d: dest(int)): unit = ()

let main: int = 0
    |};

  (* Test 42: Destination used in one branch only *)
  run_reject_test
    ~name: "Reject: destination not used on every path"
    ~expected: "not on every path"
    {|
let fill_if(n: int)(d: dest(int)): unit =
  ifz(n) then fill(d)(1) else ()

let main: int = 0
    |};

  (* Test 43: Sub-destination dropped *)
  run_reject_test
    ~name: "Reject: sub-destination never used"
    ~expected: "never used"
    {|
data pair: type where
  { mkpair: int -> int -> pair
  }

let half(x: int)(d: dest(pair)): unit =
  let (d1, d2) = d @ mkpair in
  fill(d1)(x)

let main: int = 0
    |};

  (* Test 44: A polymorphic function may duplicate its argument *)
  run_reject_test
    ~name: "Reject: unrestricted type parameter instantiated with a linear type"
    ~expected: "cannot be instantiated"
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let dup{a}(x: a): pair(a)(a) = mk_pair{a}{a}(x)(x)

let build(d: dest(int)): pair(dest(int))(dest(int)) = dup{dest(int)}(d)

let main: int = 0
    |};

  (* Test 45: A value consumed by fill is still needed afterwards *)
  run_test
    ~name: "Fill two destinations with the same value"
    ~expected: 14
    {|
data box: type where
  { mk: int -> box
  }

data two: type where
  { mk2: box -> box -> two
  }

data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let fill_both(p: pair(dest(box))(dest(box)))(x: box): unit =
  match p with
  { mk_pair{_}{_}(d1)(d2) =>
      let _ = fill(d1)(x) in
      fill(d2)(x)
  }

let run(n: int): int =
  let r = update alloc{two}() with { (d) =>
      let (d1, d2) = d @ mk2 in
      fill_both(mk_pair{dest(box)}{dest(box)}(d1)(d2))(mk(n))
    } in
  match finalize(r) with
  { mk2(a)(b) =>
      match a with { mk(i) => match b with { mk(j) => i + j } }
  }

let main: int = run(7)
    |};

  (* Test 46: Fill with integer literals *)
  run_test
    ~name: "Fill two destinations with integer literals"
    ~expected: 121
    {|
data ints: type where
  { mk2: int -> int -> ints
  }

data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let fill_both(p: pair(dest(int))(dest(int))): unit =
  match p with
  { mk_pair{_}{_}(d1)(d2) =>
      let _ = fill(d1)(1) in
      fill(d2)(2)
  }

let run(n: int): int =
  let r = update alloc{ints}() with { (d) =>
      let (d1, d2) = d @ mk2 in
      fill_both(mk_pair{dest(int)}{dest(int)}(d1)(d2))
    } in
  match finalize(r) with
  { mk2(i)(j) => n + i + (j * 10)
  }

let main: int = run(100)
    |};

  (* Test 47: A method that does not use the captured destination *)
  run_reject_test
    ~name: "Reject: method drops a captured destination"
    ~expected: "not on every path"
    {|
code lin cell: type where
  { get: cell -> dest(int)
  ; skip: cell -> unit
  }

let mk_cell(d: dest(int)): cell =
  new cell { get => d; skip => () }

let main: int = 0
    |};

  (* Test 48: An unrestricted object can be observed any number of times *)
  run_reject_test
    ~name: "Reject: destination captured by an unrestricted object"
    ~expected: "captured by an unrestricted object"
    {|
code cell: type where
  { get: cell -> dest(int)
  }

let mk_cell(d: dest(int)): cell =
  new cell { get => d }

let main: int = 0
    |};

  (* Test 49: A function that captures a destination can be called once *)
  run_test
    ~name: "One-shot function capturing a destination"
    ~expected: 7
    {|
data box: type where
  { mk: int -> box
  }

code lin once: type -> type -> type where
  { call: {a}{b} once(a)(b) -> a -> b
  }

let filler(d: dest(box)): once(box)(unit) =
  new once(box)(unit) { call(v) => fill(d)(v) }

let run(n: int): int =
  let r = update alloc{box}() with { (d) =>
      call{box}{unit}(filler(d))(mk(n))
    } in
  match finalize(r) with
  { mk(i) => i
  }

let main: int = run(7)
    |};

  (* Test 50: A lambda is an unrestricted object *)
  run_reject_test
    ~name: "Reject: destination captured by a lambda"
    ~expected: "captured by an unrestricted object"
    {|
data box: type where
  { mk: int -> box
  }

let twice(f: box -> unit)(x: int): unit =
  let _ = f(mk(x)) in
  f(mk(x + 1))

let run(d: dest(box))(x: int): unit =
  twice(fun(v: box) => fill(d)(v))(x)

let main: int = 0
    |};

  (* Test 51: A partial application that holds a destination is one-shot *)
  run_reject_test
    ~name: "Reject: destination captured by a partial application"
    ~expected: "box -> unit ≠ box -o unit"
    {|
data box: type where
  { mk: int -> box
  }

let fill_with(d: dest(box))(v: box): unit = fill(d)(v)

let twice(f: box -> unit)(x: int): unit =
  let _ = f(mk(x)) in
  f(mk(x + 1))

let run(d: dest(box))(x: int): unit =
  twice(fill_with(d))(x)

let main: int = 0
    |};

  (* Test 52: A linear object is observed exactly once *)
  run_reject_test
    ~name: "Reject: linear object observed twice"
    ~expected: "used more than once"
    {|
data box: type where
  { mk: int -> box
  }

code lin cell: type where
  { get: cell -> dest(box)
  }

let both(c: cell)(x: int): unit =
  let _ = fill(get(c))(mk(x)) in
  fill(get(c))(mk(x + 1))

let main: int = 0
    |};

  (* Test 53: Data that holds a destination has to be declared linear *)
  run_reject_test
    ~name: "Reject: unrestricted data type with a linear field"
    ~expected: "declare it with `data lin`"
    {|
data wrap: type where
  { w: dest(int) -> wrap
  }

let main: int = 0
    |};

  (* Test 54: Linear data is matched exactly once *)
  run_reject_test
    ~name: "Reject: linear data used twice"
    ~expected: "used more than once"
    {|
data box: type where
  { mk: int -> box
  }

data lin wrap: type where
  { w: dest(box) -> wrap
  }

let fill_w(p: wrap)(v: box): unit =
  match p with
  { w(d) => fill(d)(v)
  }

let both(p: wrap)(x: int): unit =
  let _ = fill_w(p)(mk(x)) in
  fill_w(p)(mk(x + 1))

let main: int = 0
    |};

  (* Test 55: An incomplete value is linear, like its destination *)
  run_reject_test
    ~name: "Reject: lack used twice"
    ~expected: "used more than once"
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let dup(z: lack(int)(dest(int))): pair(lack(int)(dest(int)))(lack(int)(dest(int))) =
  mk_pair{lack(int)(dest(int))}{lack(int)(dest(int))}(z)(z)

let main: int = 0
    |};

  (* Test 56: A linear type parameter can be instantiated at any type *)
  run_test
    ~name: "Linear type parameter"
    ~expected: 7
    {|
data box: type where
  { mk: int -> box
  }

let id{lin a}(x: a): a = x

let run(n: int): int =
  let r = update alloc{box}() with { (d) =>
      fill(id{dest(box)}(d))(mk(id{int}(n)))
    } in
  match finalize(r) with
  { mk(i) => i
  }

let main: int = run(7)
    |};

  (* Test 57: Its values are used exactly once *)
  run_reject_test
    ~name: "Reject: value of a linear type parameter used twice"
    ~expected: "used more than once"
    {|
data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let dup{lin a}(x: a): pair(a)(a) = mk_pair{a}{a}(x)(x)

let main: int = 0
    |};

  (* Test 58: A value of an erased type can be passed on but not used *)
  run_test
    ~name: "Erased type"
    ~expected: 3
    {|
data era token: type where
  { tok: token
  }

let guarded(t: token)(n: int): int = n

let main: int = guarded(tok)(3)
    |};

  run_reject_test
    ~name: "Reject: value of an erased type used"
    ~expected: "must not be used"
    {|
data era token: type where
  { tok: token
  }

let leak(t: token): token = t

let main: int = 0
    |};

  (* Test 60: The third use needs a copy of a copy *)
  run_test
    ~name: "Variable consumed by three constructors"
    ~expected: 7
    {|
data box: type where
  { mk: int -> box
  }

data w: type where
  { wrap: box -> w
  }

data three: type where
  { mk3: w -> w -> w -> three
  }

let build(b: box): three =
  let w1 = wrap(b) in
  let w2 = wrap(b) in
  let w3 = wrap(b) in
  mk3(w1)(w2)(w3)

let get(t: three): int =
  match t with
  { mk3(a)(b)(c) =>
      match c with { wrap(x) => match x with { mk(n) => n } }
  }

let main: int = get(build(mk(7)))
    |};

  (* Test 61: A match consumes its scrutinee *)
  run_test
    ~name: "Scrutinee used again in its branch"
    ~expected: 632
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let sum(xs: list(int)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => x + sum(rest)
  }

let len(xs: list(int)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => 1 + len(rest)
  }

let both(xs: list(int)): int =
  match xs with
  { nil{_} => 0
  ; cons{_}(x)(rest) => (sum(xs) * 100) + (len(xs) * 10) + len(rest)
  }

let main: int = both(cons{int}(1)(cons{int}(2)(cons{int}(3)(nil{int}))))
    |};

  (* Test 62: Both arguments need their own name *)
  run_test
    ~name: "Constructor applied to the same variable twice"
    ~expected: 77
    {|
data box: type where
  { mk: int -> box
  }

data pair: type -> type -> type where
  { mk_pair: {a}{b} a -> b -> pair(a)(b)
  }

let unbox(b: box): int = match b with { mk(n) => n }

let dup(b: box): pair(box)(box) = mk_pair{box}{box}(b)(b)

let main: int =
  match dup(mk(7)) with
  { mk_pair{_}{_}(x)(y) => unbox(x) + (unbox(y) * 10)
  }
    |};

  (* Test 63: The destination of the last field is not the root destination *)
  run_test
    ~name: "Unfold a three-field constructor"
    ~expected: 321
    {|
data box: type where
  { mk: int -> box
  }

data three: type where
  { mk3: box -> box -> box -> three
  }

let fill3(x: box)(d: dest(three)): unit =
  let (d1, d2, d3) = d @ mk3 in
  let _ = fill(d1)(mk(1)) in
  let _ = fill(d2)(mk(2)) in
  fill(d3)(x)

let run(n: int): int =
  let r = update alloc{three}() with { (d) => fill3(mk(n))(d) } in
  match finalize(r) with
  { mk3(a)(b)(c) =>
      match a with { mk(i) => match b with { mk(j) => match c with { mk(k) =>
        i + (j * 10) + (k * 100) } } }
  }

let main: int = run(3)
    |};

  (* Test 64: The same below the root *)
  run_test
    ~name: "Unfold a three-field constructor recursively"
    ~expected: 78
    {|
data tri: type where
  { tip: int -> tri
  ; fork: tri -> tri -> tri -> tri
  }

let build(n: int)(d: dest(tri)): unit =
  ifz(n) then fill(d)(tip(1))
  else
    let (d1, d2, d3) = d @ fork in
    let _ = build(n - 1)(d1) in
    let _ = fill(d2)(tip(10)) in
    build(n - 1)(d3)

let sum(t: tri): int =
  match t with
  { tip(n) => n
  ; fork(a)(b)(c) => sum(a) + sum(b) + sum(c)
  }

let run(n: int): int =
  let r = update alloc{tri}() with { (d) => build(n)(d) } in
  sum(finalize(r))

let main: int = run(3)
    |};

  (* Test 65: A boxed last field is not a filled root destination *)
  run_test
    ~name: "Three-field constructor matched inside a definition"
    ~expected: 1322
    {|
data box: type where
  { mk: int -> box
  }

data w: type where
  { wrap: box -> w
  }

data three: type where
  { mk3: w -> w -> w -> three
  }

let unw(x: w): int = match x with { wrap(b) => match b with { mk(n) => n } }

let get(t: three)(z: int): int =
  let y = z + 1 in
  match t with
  { mk3(a)(b)(c) => y + unw(a) + (unw(b) * 10) + (unw(c) * 100)
  }

let main: int = get(mk3(wrap(mk(1)))(wrap(mk(2)))(wrap(mk(3))))(1000)
    |};

  (* Test 66: The block of a filled root destination can be shared *)
  run_test
    ~name: "Finalized value used three times"
    ~expected: 444
    {|
data box: type where
  { mk: int -> box
  }

let unbox(b: box): int = match b with { mk(n) => n }

let run(x: int): int =
  let r = update alloc{box}() with { (d) => fill(d)(mk(x)) } in
  let b = finalize(r) in
  unbox(b) + (unbox(b) * 10) + (unbox(b) * 100)

let main: int = run(4)
    |};

  (* Test 67: The type of the match is only known from its branches *)
  run_test
    ~name: "Match bound by a let"
    ~expected: 1
    {|
data box: type where
  { mk: int -> box
  }

data lin wrap: type where
  { w: dest(box) -> wrap
  }

let run(x: int): int =
  let r = update alloc{box}() with { (d) =>
      let p = w(d) in
      let _ = match p with { w(d1) => fill(d1)(mk(x)) } in
      ()
    } in
  match finalize(r) with
  { mk(n) => n
  }

let main: int = run(1)
    |};

  (* Test 68: Its branches have to agree on that type *)
  run_reject_test
    ~name: "Reject: match branches of different types"
    ~expected: "unification failed: int ≠ unit"
    {|
data bool: type where
  { tt: bool
  ; ff: bool
  }

let f(b: bool): int =
  let x = match b with { tt => 1 ; ff => () } in
  0

let main: int = 0
    |};

  (* Test 69: The same function fills the hole of an int and int fields *)
  run_test
    ~name: "Alloc at int"
    ~expected: 765
    {|
data ints: type where
  { mk2: int -> int -> ints
  }

let put(d: dest(int))(n: int): unit = fill(d)(n)

let run(n: int): int =
  let r = update alloc{int}() with { (d) => put(d)(n) } in
  let s = update alloc{ints}() with { (d) =>
      let (a, b) = d @ mk2 in
      let _ = put(a)(n + 1) in
      put(b)(n + 2)
    } in
  match finalize(s) with
  { mk2(x)(y) => finalize(r) + (x * 10) + (y * 100)
  }

let main: int = run(5)
    |};

  (* Test 70: The type is int only after monomorphization *)
  run_test
    ~name: "Alloc at int through polymorphic functions"
    ~expected: 6
    {|
let mk{a}(u: unit): lack(a)(dest(a)) = alloc{a}()

let fin{a}(r: lack(a)(unit)): a = finalize(r)

let run(n: int): int =
  let r = update mk{int}(()) with { (d) => fill(d)(n) } in
  fin{int}(r) + 1

let main: int = run(5)
    |};

  (* Test 71: An int with a hole is held in data and passed through updates *)
  run_test
    ~name: "Alloc at int held in data"
    ~expected: 28
    {|
data lin held: type where
  { hold: lack(int)(dest(int)) -> int -> held
  }

let later(h: held): int =
  match h with
  { hold(l)(n) =>
      let l2 = update l with { (d) => fill(d)(n * 3) } in
      let l3 = update l2 with { (u) => u } in
      finalize(l3) + n
  }

let main: int = later(hold(alloc{int}())(7))
    |};

  (* Test 72: The hidden type of a package is only known inside the match;
     the match is compiled once per type that is packed *)
  run_test
    ~name: "Existential package"
    ~expected: 5
    {|
data enum: type where
  { A: enum
  ; B: enum
  }

data some: type where
  { pack: {a} a -> (a -> a) -> (a -> int) -> some
  }

let use(p: some): int =
  match p with
  { pack{a}(v)(step)(f) => f(step(v))
  }

let flip(e: enum): enum =
  match e with
  { A => B
  ; B => A
  }

let rank(e: enum): int =
  match e with
  { A => 0
  ; B => 1
  }

let main: int =
  use(pack{int}(2)(fun(z: int) => z + 1)(fun(z: int) => z + 1))
    + use(pack{enum}(A)(flip)(rank))
    |};

  (* Test 73: So it cannot be the type of the match *)
  run_reject_test
    ~name: "Reject: pattern type variable escapes"
    ~expected: "mentions type variable a, which is bound by a pattern"
    {|
data some: type where
  { pack: {a} a -> (a -> int) -> some
  }

let leak(p: some): int =
  let x = match p with { pack{a}(v)(f) => v } in
  0

let main: int = 0
    |};

  (* Test 74: A type variable of a pattern is not any type one likes *)
  run_reject_test
    ~name: "Reject: pattern type variable used as a known type"
    ~expected: "unification failed: vec(a)('nat.zero) ≠ vec(a)(m)"
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let bad{a}{n: nat}(v: vec(a)(n)): vec(a)(zero) =
  match v with
  { nil{_} => nil{a}
  ; cons{_}{m}(x)(xs) => xs
  }

let main: int = 0
    |};

  (* Test 75: What a pattern reveals about a type holds in its branch only *)
  run_reject_test
    ~name: "Reject: inferred type relies on a refinement"
    ~expected: "relies on n = 'nat.zero"
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let f{a}{n: nat}(v: vec(a)(n)): int =
  let w = match v with { nil{_} => v ; cons{_}{m}(x)(xs) => v } in
  0

let main: int = 0
    |};

  (* Test 76: Nothing says what the type of x is *)
  run_reject_test
    ~name: "Reject: type left unknown"
    ~expected: "cannot infer type"
    {|
let f(n: int): int =
  let id = fun x => x in
  n

let main: int = 0
    |};

  (* Test 77: An annotation has to be the type of a value *)
  run_reject_test
    ~name: "Reject: ill-kinded annotation"
    ~expected: "kind mismatch in list: expected type"
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let f(n: int): int =
  let g: list -> int = fun x => 0 in
  n

let main: int = 0
    |};

  (* Test 78: Reduce may not inline a binder that is also passed on *)
  run_test
    ~name: "Object and continuation invoked once and passed on"
    ~expected: 23
    {|
code cell: type where
  { get: cell -> int
  }

let read(c: cell): int = get(c)

let f(n: int): int = 1 + (ifz(n) then 5 else f(n - 1))

let main: int =
  let c = new cell { get => 7 } in
  get(c) + read(c) + f(3)
    |};

  (* Test 79: ∀ types over a type parameter, in a field, never instantiated *)
  run_test
    ~name: "Higher-rank types of other shapes"
    ~expected: 42
    {|
data enum: type where
  { A: enum
  ; B: enum
  }

data box: type where
  { mk: ({c} c -> c) -> box
  }

let pick(e: enum)(x: int): int =
  match e with
  { A => 0
  ; B => x
  }

let konst_of{a}(x: a): {c} c -> a = fun{c}(z: c) => x

let get_int(o: {c} c -> int): int = o{enum}(A) + o{int}(5)

let get_enum(o: {c} c -> enum): enum = o{int}(1)

let unbox(b: box): int =
  match b with
  { mk(g) => g{int}(2)
  }

let ignore(g: {c} c -> unit)(x: int): int = x

let main: int =
  pick(get_enum(konst_of{enum}(B)))(get_int(konst_of{int}(20)))
    + unbox(mk(fun{c}(z: c) => z))
    + ignore(fun{c}(z: c) => ())(0)
    |};

  (* Test 80: A ∀ type instantiated at ever larger types *)
  run_reject_test
    ~name: "Reject: higher-rank instantiation that grows"
    ~expected: "growing cycle"
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let grow(g: {c} c -> int)(x: int): int =
  g{int}(x) + grow(fun{d}(w: d) => g{list(d)}(nil{d}))(x)

let main: int = grow(fun{c}(z: c) => 1)(0)
    |};

  (* Test 81: add is called in types; head needs add(1)(1) to be a successor *)
  run_test
    ~name:"Promoted function (append)"
    ~expected:42
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let add(m: nat)(n: nat): nat =
  match m with
  { zero => n
  ; succ(k) => succ(add(k)(n))
  }

let append{a}{m: nat}{n: nat}(xs: vec(a)(m))(ys: vec(a)(n)): vec(a)(add(m)(n)) =
  match xs with
  { nil{_} => ys
  ; cons{_}{k}(x)(rest) => cons{a}{add(k)(n)}(x)(append{a}{k}{n}(rest)(ys))
  }

let head{a}{n: nat}(v: vec(a)(succ(n))): a =
  match v with
  { cons{_}{_}(x)(rest) => x
  }

let main: int =
  let xs = cons{int}{zero}(42)(nil{int}) in
  let ys = cons{int}{zero}(7)(nil{int}) in
  head{int}{succ(zero)}(append{int}{succ(zero)}{succ(zero)}(xs)(ys))
    |};

  (* Test 82: add(m)(n) is a successor or not, depending on m *)
  run_reject_test
    ~name: "Reject: match on a value whose index is a stuck call"
    ~expected: "indexed by m first"
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let add(m: nat)(n: nat): nat =
  match m with
  { zero => n
  ; succ(k) => succ(add(k)(n))
  }

let empty{a}{m: nat}{n: nat}(v: vec(a)(add(m)(n))): int =
  match v with
  { nil{_} => 1
  ; cons{_}{k}(x)(rest) => 0
  }

let main: int = 0
    |};

  (* Test 83: Matching could never tell if such a constructor applies *)
  run_reject_test
    ~name: "Reject: call in the result type of a constructor"
    ~expected: "result type of join must not call a definition"
    {|
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

data rope: nat -> type where
  { leaf: rope(succ(zero))
  ; join: {m: nat}{n: nat} rope(m) -> rope(n) -> rope(add(m)(n))
  }

let add(m: nat)(n: nat): nat =
  match m with
  { zero => n
  ; succ(k) => succ(add(k)(n))
  }

let main: int = 0
    |};

  (* Test 84: One-shot functions hold a linear value: a lambda written with
     =o, and a definition applied to its linear argument only *)
  run_test
    ~name: "One-shot functions"
    ~expected: 42
    {|
data lin ticket: type where
  { issue: int -> ticket
  }

let redeem(t: ticket): int =
  match t with
  { issue(n) => n
  }

let spend(t: ticket)(n: int): int = redeem(t) + n

let keep(t: ticket): int -o int = fun n =o redeem(t) + n

let once(f: int -o int)(n: int): int = f(n)

let main: int =
  let f = spend(issue(30)) in
  once(keep(issue(9)))(1) + f(2)
    |};

  (* Test 85: Such a function is called exactly once *)
  run_reject_test
    ~name: "Reject: one-shot function called twice"
    ~expected: "linear variable f must be used exactly once"
    {|
data lin ticket: type where
  { issue: int -> ticket
  }

let redeem(t: ticket): int =
  match t with
  { issue(n) => n
  }

let spend(t: ticket)(n: int): int = redeem(t) + n

let main: int =
  let f = spend(issue(40)) in
  f(1) + f(1)
    |};

  (* Test 86: There is no conversion from -o to -> *)
  run_reject_test
    ~name: "Reject: one-shot function where an unrestricted one is expected"
    ~expected: "int -> int ≠ int -o int"
    {|
data lin ticket: type where
  { issue: int -> ticket
  }

let redeem(t: ticket): int =
  match t with
  { issue(n) => n
  }

let spend(t: ticket)(n: int): int = redeem(t) + n

let twice(f: int -> int): int = f(1) + f(1)

let main: int = twice(spend(issue(40)))
    |};

  (* Test 87: The components of a structure are reached by path, also
     constructors in patterns; inside it they are in scope *)
  run_test
    ~name: "Nested structures"
    ~expected: 42
    {|
module Nat = struct
  data nat: type where
    { zero: nat
    ; succ: nat -> nat
    }

  let add(m: nat)(n: nat): nat =
    match m with
    { zero => n
    ; succ(k) => succ(add(k)(n))
    }

  module Conv = struct
    let to_int(n: nat): int =
      match n with
      { zero => 0
      ; succ(k) => 1 + to_int(k)
      }
  end
end

let two: Nat.nat = Nat.succ(Nat.succ(Nat.zero))

let is_zero(n: Nat.nat): int =
  match n with
  { Nat.zero => 1
  ; Nat.succ(k) => 0
  }

let main: int = Nat.Conv.to_int(Nat.add(two)(two)) + 38 + is_zero(two)
    |};

  (* Test 88: A definition of one structure is called in the types of another *)
  run_test
    ~name: "Promoted function of another structure"
    ~expected: 42
    {|
module Nat = struct
  data nat: type where
    { zero: nat
    ; succ: nat -> nat
    }

  let add(m: nat)(n: nat): nat =
    match m with
    { zero => n
    ; succ(k) => succ(add(k)(n))
    }
end

module Vec = struct
  data vec: type -> Nat.nat -> type where
    { nil: {a} vec(a)(Nat.zero)
    ; cons: {a}{n: Nat.nat} a -> vec(a)(n) -> vec(a)(Nat.succ(n))
    }

  let append{a}{m: Nat.nat}{n: Nat.nat}(xs: vec(a)(m))(ys: vec(a)(n)): vec(a)(Nat.add(m)(n)) =
    match xs with
    { nil{_} => ys
    ; cons{_}{k}(x)(rest) => cons{a}{Nat.add(k)(n)}(x)(append{a}{k}{n}(rest)(ys))
    }

  let head{a}{n: Nat.nat}(v: vec(a)(Nat.succ(n))): a =
    match v with
    { cons{_}{_}(x)(rest) => x
    }
end

let main: int =
  let xs = Vec.cons{int}{Nat.zero}(42)(Vec.nil{int}) in
  let ys = Vec.cons{int}{Nat.zero}(7)(Vec.nil{int}) in
  Vec.head{int}{Nat.succ(Nat.zero)}(Vec.append{int}{Nat.succ(Nat.zero)}{Nat.succ(Nat.zero)}(xs)(ys))
    |};

  (* Test 89: Two structures can use the same names *)
  run_test
    ~name: "Same names in two structures"
    ~expected: 42
    {|
module A = struct
  data t: type where { mk: int -> t }
  let f(x: t): int = match x with { mk(n) => n + 1 }
end

module B = struct
  data t: type where { mk: int -> t }
  let f(x: t): int = match x with { mk(n) => n * 2 }
end

let main: int = A.f(A.mk(20)) + B.f(B.mk(10)) + 1
    |};

  (* Test 90: A module is in scope only after its definition *)
  run_reject_test
    ~name: "Reject: reference to a later module"
    ~expected: "Unbound module: M"
    {|
let main: int = M.f(41)

module M = struct
  let f(x: int): int = x + 1
end
    |};

  (* Test 91: Outside a sealed module, an abstract type is not what
    implements it *)
  run_reject_test
    ~name: "Reject: sealed type used as its implementation"
    ~expected: "int ≠ Counter.t"
    {|
signature COUNTER = sig
  type t
  let zero: t
  let incr(c: t): t
  let read(c: t): int
end

module Counter: COUNTER = struct
  type t = int
  let zero: t = 0
  let incr(c: t): t = c + 1
  let read(c: t): int = c
end

let main: int = Counter.zero + 42
    |};

  (* Test 92: The usage that a signature gives an abstract type binds its
    clients, whatever implements it *)
  run_reject_test
    ~name: "Reject: linear abstract type used twice"
    ~expected: "linear variable x must be used exactly once"
    {|
module Ticket: sig
  type lin t
  let issue(n: int): t
  let redeem(x: t): int
end = struct
  type t = int
  let issue(n: int): t = n
  let redeem(x: t): int = x
end

let twice(x: Ticket.t): int = Ticket.redeem(x) + Ticket.redeem(x)

let main: int = twice(Ticket.issue(21))
    |};

  (* Test 93: Clients of an unrestricted abstract type may copy its values *)
  run_reject_test
    ~name: "Reject: unrestricted abstract type implemented by a linear one"
    ~expected: "the type t does not match its specification"
    {|
module Ticket: sig
  type t
  let issue(n: int): t
  let redeem(x: t): int
end = struct
  data lin t: type where { mk: int -> t }
  let issue(n: int): t = mk(n)
  let redeem(x: t): int = match x with { mk(n) => n }
end

let twice(x: Ticket.t): int = Ticket.redeem(x) + Ticket.redeem(x)

let main: int = twice(Ticket.issue(21))
    |};

  (* Test 94: Whether intlit can build an expr(S.t) depends on what S.t is *)
  run_reject_test
    ~name: "Reject: match that needs to know an abstract type"
    ~expected: "missing intlit"
    {|
module S: sig
  type t
  let x: t
end = struct
  type t = int
  let x: t = 1
end

data expr: type -> type where
  { intlit: int -> expr(int)
  ; other: {a} a -> expr(a)
  }

let f(e: expr(S.t)): int =
  match e with
  { other{_}(x) => 1
  }

let main: int = f(other{S.t}(S.x)) + 41
    |};

  (* Test 95: A functor of two parameters, applied to the same module twice *)
  run_test
    ~name: "Functor of two parameters"
    ~expected: 42
    {|
signature ORD = sig
  type t
  let less(x: t)(y: t): int
end

module IntOrd = struct
  type t = int
  let less(x: int)(y: int): int =
    ifz(y) then 0 else ifz(x) then 1 else less(x - 1)(y - 1)
end

module Pair = functor (A: ORD) => functor (B: ORD) => struct
  data t: type where { pair: A.t -> B.t -> t }
  let less(p: t)(q: t): int =
    match p with
    { pair(a1)(b1) =>
        match q with
        { pair(a2)(b2) =>
            ifz(A.less(a1)(a2)) then
              (ifz(A.less(a2)(a1)) then B.less(b1)(b2) else 0)
            else 1
        }
    }
end

module IntPair = Pair(IntOrd)(IntOrd)

let main: int =
  40 * IntPair.less(IntPair.pair(1)(2))(IntPair.pair(1)(3))
  + IntPair.less(IntPair.pair(0)(9))(IntPair.pair(1)(3))
  + IntPair.less(IntPair.pair(2)(1))(IntPair.pair(3)(0))
  + IntPair.less(IntPair.pair(1)(3))(IntPair.pair(1)(2))
    |};

  (* Test 96: Each application of a functor declares the types of its body
    anew *)
  run_reject_test
    ~name: "Reject: types of two applications of a functor mixed"
    ~expected: "A.t ≠ B.t"
    {|
module Empty = struct end

module Token = functor (X: sig end) => struct
  data t: type where { mk: int -> t }
  let get(x: t): int = match x with { mk(n) => n }
end

module A = Token(Empty)
module B = Token(Empty)

let main: int = A.get(B.mk(42))
    |};

  (* Test 97: In the functor f(x) is one-shot, as X.t is linear. It stays
    so where X.t is int. *)
  run_test
    ~name: "One-shot function over a linear abstract type"
    ~expected: 42
    {|
signature TICKET = sig
  type lin t
  let issue(n: int): t
  let redeem(x: t): int
end

module Spend = functor (X: TICKET) => struct
  let f(x: X.t)(n: int): int = X.redeem(x) + n
  let once(g: int -o int): int = g(1)
  let run(n: int): int = once(f(X.issue(n)))
end

module IntTicket = struct
  type t = int
  let issue(n: int): t = n
  let redeem(x: t): int = x
end

module A = Spend(IntTicket)

let main: int = A.run(41)
    |};

  (* Test 98: The components of an opened module by their own names *)
  run_test
    ~name: "Open"
    ~expected: 42
    {|
module Lib = struct
  module Nat = struct
    data nat: type where
      { zero: nat
      ; succ: nat -> nat
      }
    type count = nat
    let to_int(n: nat): int =
      match n with
      { zero => 0
      ; succ(k) => 1 + to_int(k)
      }
  end
  let twice(n: int): int = n + n
end

open Lib
open Nat

let pred(n: count): nat =
  match n with
  { zero => zero
  ; succ(k) => k
  }

let main: int = twice(20) + to_int(pred(succ(succ(succ(zero)))))
    |};

  (* Test 99: What main does not reach is checked in Melcore, not compiled *)
  run_test
    ~name: "Unreachable definition that cannot be monomorphized"
    ~expected: 42
    {|
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

let grow{a}(x: a)(n: int): int =
  ifz(n) then 0 else grow{list(a)}(cons{a}(x)(nil{a}))(n - 1)

let dead(n: int): int = grow{int}(1)(n)

let main: int = 42
    |};

  (* Test 100: A program of two files *)
  run_test
    ~name: "Library file and program file"
    ~expected: 42
    ~before: [{|
module Lib = struct
  let twice(n: int): int = n + n
end
    |}]
    {|
open Lib

let main: int = twice(21)
    |};

  (* Test 101: A file sees the files before it only *)
  run_reject_test
    ~name: "Reject: reference to a later file"
    ~expected: "Unbound: helper"
    ~before: [{|
let main: int = helper(41)
    |}]
    {|
let helper(n: int): int = n + 1
    |};

  (* Final Summary *)
  print_endline "════════════════════════════════════════════════════════════════";
  Printf.printf "Results: %d/%d tests passed\n" !pass_count !test_count;
  print_endline "════════════════════════════════════════════════════════════════"
