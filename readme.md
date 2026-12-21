# Compiling with Sequent Calculus

A compiler for a functional ML-like language with generalized algebraic data types (GADTs) and codata types, higher kinded types, parametric higher rank polymorphism and implicit data kinds, compiled through a series of intermediate representations based on sequent calculus.

## Key Features

### Surface Language

- **ML-style syntax** with type inference and bidirectional type checking.
- **Generalized algebraic data types (GADTs)** with pattern matching.
- **Generalized algebraic codata types** (observations/destructors) with copattern matching.
- **Polymorphism**, including higher rank.
- **Higher-kinded types** for type-level abstraction.
- **Data kinds** similar to Haskell's DataKinds extension: both (nice enough) data types and functions between them are automatically promoted to the kind level.
- **Destination** types for functional style destination-passing.
- **Linear types** in QTT style.
- **Generative modules** in ML style (including functors), and modules as values.
- **Integers, floats and booleans** with `+ - * / %`, `==`, `<`, `&&`, `||` (both operands are evaluated), `not(c)` and `if(c) then .. else ..`


### Compilation Pipeline

1. **Surface Language (Lang)**
2. **Melcore** Desugared and fully type annotated 
3. **Core** Polarized sequent calculus
4. **Monomorphized Core** (including of higher rank)
5. **Focused** Normalized ("focused") representation
6. **Axil** Linearized and monomorphized representation
7. **ASM** Currently only AArch64/Arm64

## Language Examples

This example shows data and codata declarations:
```melcore
data option: type -> type where
  { none: {a} option(a)
  ; some: {a} a -> option(a)
  }

code stream: type -> type where
  { state: {a} stream(a) -> a
  ; next: {a} stream(a) -> option(stream(a))
  }

let ints_from(i: int): stream(int) =
  new { state => i
      ; next => some(ints_from(i + 1))
      }
```

Here is an example making use of GADT and data kind features:

```melcore
data nat: type where
  { zero: nat
  ; succ: nat -> nat
  }

--- Here `nat` in the signature is a kind. Promotion is automatic.
data single_nat: nat -> type where
  { single_zero: single_nat(zero)
  ; single_succ: {n: nat} single_nat(n) -> single_nat(succ(n))
  }

--- Again, `nat` as a kind.
data vec: type -> nat -> type where
  { nil: {a} vec(a)(zero)
  ; cons: {a}{n: nat} a -> vec(a)(n) -> vec(a)(succ(n))
  }

let replicate{a}{n: nat}(x: a)(k: single_nat(n)): vec(a)(n) =
  match k with
  { single_zero => nil
  ; single_succ(k') => cons(x)(replicate(x)(k'))
  }

let length{a}{n: nat}(v: vec(a)(n)): single_nat(n) =
  match v with
  { nil => single_zero
  ; cons(x)(xs) => single_succ(length(xs))
  }

let add(m: nat)(n: nat): nat =
  match m with
  { zero => n
  ; succ(k) => succ(add(k)(n))
  }

--- The `add` function has been promoted to the type level!
let append{a}{m: nat}{n: nat}(xs: vec(a)(m))(ys: vec(a)(n)): vec(a)(add(m)(n)) =
  match xs with
  { nil => ys
  ; cons(x)(rest) => cons(x)(append(rest)(ys))
  }

--- Note that the compiler knows that this is safe (exhaustive).
let head{a}{n: nat}(v: vec(a)(succ(n))): a =
  match v with
  { cons(x)(rest) => x
  }
```

This example shows destinations in action, defining an optimized (tail-recursive, O(1) memory) list map function. The destination types are examples of linear types.

```melcore
data list: type -> type where
  { nil: {a} list(a)
  ; cons: {a} a -> list(a) -> list(a)
  }

--- dest(a) is a place that waits for a value of type a. It is linear: it
--- is filled exactly once, in one of two ways.
---   fill(d)(v): unit                 for d: dest(a) and v: a
---   let (d1, .., dn) = d @ c in ..   for d: dest(t) and a constructor
---                                    c: a1 -> .. -> an -> t
--- The second one puts c there and gives the places of its arguments,
--- di: dest(ai).
let map_dsp{a}{b}(f: a -> b)(xs: list(a))(ds: dest(list(b))): unit =
  match xs with
  { nil => fill(ds)(nil)
  ; cons(x)(xs) =>
      --- d: dest(b) for the head, ds: dest(list(b)) for the rest
      let (d, ds) = ds @ cons in
      let _ = fill(d)(f(x)) in
      map_dsp(f)(xs)(ds)
  }

--- lack(a)(b) is an a that is not complete yet, with a b beside it: the
--- places that are still to be filled. It is linear too.
---   alloc{a}(): lack(a)(dest(a))                nothing of the a is there
---   update t with { (x) => u }: lack(a)(c)      for t: lack(a)(b), where
---                                               u: c may use x: b
---   finalize(t): a                              for t: lack(a)(unit)
--- update works on what is beside the value; finalize gives the value
--- once no place is left.
let map{a}{b}(f: a -> b)(xs: list(a)): list(b) =
  --- init: lack(list(b))(dest(list(b)))
  let init = alloc{list(b)}() in
  --- r: lack(list(b))(unit)
  let r = update init with { (ds) => map_dsp(f)(xs)(ds) } in
  finalize(r)
```

Usage annotations say how often the values of a type are used: `lin` exactly once, `era` never, and `unr` (the default) any number of times. They go on data and codata declarations and on type parameters:

```melcore
--- A ticket has to be used exactly once
data lin ticket: type where
  { issue: int -> ticket
  }

--- A variable of an erased type must not be used at all
data era permit: type where
  { granted: permit
  }

let redeem(t: ticket): int =
  match t with
  { issue(n) => n
  }

--- `lin a` may be instantiated with a linear type, so x is used exactly once
let pass{lin a}(x: a): a = x

let admit(p: permit)(t: ticket): int = redeem(pass(t))

let main(): int = admit(granted)(issue(42))
```

The type checker rejects `redeem(t) + redeem(t)` (used more than once), a function that ignores its ticket (never used), a function that returns its permit (erased variable used), and `pass(t)` if `a` is declared without `lin`.

A type variable takes the annotation wherever it is bound: in a definition, a function (`fun{lin a}(x: a) => x`), a ∀ type (`{lin a} a -> a`), a constructor or a destructor. A constructor can hide a linear type behind `{lin t}`; where it is matched, the values of `t` are used exactly once:

```melcore
--- Any type can be the state of a counter, also a linear one
data counter: type where
  { count: {lin t} (int -> t) -> (t -> t) -> (t -> int) -> counter
  }

let run(c: counter)(n: int): int =
  match c with
  { count{t}(make)(step)(read) => read(step(make(n)))
  }
```

A type variable of higher kind stands for a data type, or for a type alias (`{Array.t}`, written and not inferred), and takes arguments like one. This is a possible way to define the dictionary of a monad, and a definition for any monad:

```melcore
code monad: (type -> type) -> type where
  { return: {m: type -> type}{a} monad(m) -> a -> m(a)
  ; bind: {m: type -> type}{a}{b} monad(m) -> m(a) -> (a -> m(b)) -> m(b)
  }

let add{m: type -> type}(d: monad(m))(mx: m(int))(my: m(int)): m(int) =
  bind{m}{int}{int}(d)(mx)(fun(x: int) =>
    bind{m}{int}{int}(d)(my)(fun(y: int) =>
      return{m}{int}(d)(x + y)))
```

The language also has a syntax sugar similar to F# computation expressions or Haskell do-notation. (Not based on the codata interpretation above, but instead on `bind` and `return` implemented in a module.)
Here is an example with a linear state monad. Note the syntax for one-shot (linear) lambdas. A `let!` can take apart what it binds, as a `let` can: `let! (x, y) = t in u` for a pair, and `let! c(x)(y) = t in u` for a value of a type with the one constructor `c`. A pair is written `(t, u)`, which stands for `Tuple.make(t)(u)`.

```melcore
open Stdlib

data lin state: type -> type -> type where
  { st: {s}{a} (s -o tuple(a)(s)) -> state(s)(a)
  }

module LinState = struct
  let run{s}{a}(m: state(s)(a))(x: s): tuple(a)(s) =
    let st(f) = m in f(x)

  let return{s}{a}(x: a): state(s)(a) = st(fun z =o (x, z))

  let bind{s}{a}{b}(m: state(s)(a))(f: a -o state(s)(b)): state(s)(b) =
    st(fun z =o let (v, z2) = run(m)(z) in run(f(v))(z2)) 

  let tick(): state(int)(unit) = st(fun z =o ((), z + 1))

  let get(): state(int)(int) = st(fun z =o (z, z))
end

let put_into(d: dest(int)): state(int)(unit) =
  do LinState {
    let! u = LinState.tick() in
    let! z = LinState.get() in
    return! fill(d)(z)
  }

let main(): int =
  let init = alloc{int}() in
  let r =
    update init with
    { (d) => let (u, z) = LinState.run(put_into(d))(41) in u
    }
  in
  finalize(r)
```

A module can be a value. `(module M: S)` is the module `M` as a value of the type `(module S)`, for a named signature `S`, and `let module X = (val t: S) in u` opens such a value in `u`, where alone its abstract types are known. `(module S with type t = a)` is the signature at a type, which makes a module a dictionary for that type. Here the monad of a `do` block is chosen when the program runs. Neither carrier is behind a data type:

```melcore
signature RUNNER = sig
  type m: type -> type
  val return{a}(x: a): m(a)
  val bind{a}{b}(x: m(a))(f: a -> m(b)): m(b)
  val ask: m(int)
  val run(x: m(int))(e: int): int
end

module Reader = struct
  type m(a: type) = int -> a
  let return{a}(x: a): m(a) = fun(e: int) => x
  let bind{a}{b}(x: m(a))(f: a -> m(b)): m(b) =
    fun(e: int) => f(x(e))(e)
  let ask: m(int) = fun(e: int) => e
  let run(x: m(int))(e: int): int = x(e)
end

module Identity = struct
  type m(a: type) = a
  let return{a}(x: a): a = x
  let bind{a}{b}(x: a)(f: a -> b): b = f(x)
  let ask: int = 100
  let run(x: int)(e: int): int = x
end

let twice(p: (module RUNNER))(e: int): int =
  let module M = (val p: RUNNER) in
  M.run(do M {
    let! a = M.ask in
    let! b = M.ask in
    return! a + b
  })(e)

let choose(n: int): (module RUNNER) =
  if(n == 0) then
    (module Reader: RUNNER)
  else
    (module Identity: RUNNER)

let main(): int =
  twice(choose(0))(21) + twice(choose(1))(0)
```

Strings and output are library code, in the modules `Str` and `Io` of the standard library. A string literal is a new string of `Str`. Strings are linear: `Str.length` gives the string back in a pair with its length, and `Io.print` ends it. With `&greeting` as the argument, the `let` takes that pair apart: it stands for `let (n, greeting) = Str.length(greeting) in`. A `let!` takes a `&` the same way: `let! x = f(&y) in u` stands for `let! (x, y) = f(y) in u`. This is `examples/hello.mc`:

```melcore
open Stdlib

--- Prints a greeting. The result of main, which the program prints at
--- its end, is the number of bytes of the greeting.
let main(): int =
  let greeting = "Hello, world!\n" in
  let n = Str.length(&greeting) in
  let _ = Io.print(greeting) in
  n
```

```bash
$ dune exec bin/compile.exe -- --link mc/stdlib.mc examples/hello.mc examples/hello/hello
$ ./examples/hello/hello
Hello, world!
14
```

Computations run in parallel, on as many threads as the machine has processors; they are library code too, in the module `Par`, after Haskell's Par monad. A `do Par { .. }` block is a computation, of the type `Par.t(a)`, and `Par.run` runs one and gives its value. `Par.fork` starts a computation and goes on. Computations pass values through cells: `Par.var` gives the two ends of a new one, `Par.put` puts a value at the `Par.promise`, and `Par.get` takes it from the `Par.future`. A computation that gets a value which is not there yet waits without holding a thread. `Par.spawn` starts a computation and gives a future for its value. The ends of a cell are linear: a value is put once and taken once. A computation owns what it holds: a linear value moves to it, anything else that is used elsewhere too is copied for it. So no data is shared between threads.

```melcore
open Stdlib

let fib(n: int): int =
  if(n < 2) then n else fib(n - 1) + fib(n - 2)

--- The two calls as two computations, down to a size where a
--- computation would cost more than it saves
let pfib(n: int): Par.t(int) =
  do Par {
    --- No need for big cannons for small inputs.
    if(n < 25) then
      return! fib(n)
    else
      --- a: Par.future(int)
      let! a = Par.spawn(pfib(n - 1)) in
      let! b = pfib(n - 2) in
      let! x = Par.get(a) in
      return! x + b
  }

--- Waits for a string, prints it, and puts its length
let printer(f: Par.future(string))(p: Par.promise(int)): Par.t(unit) =
  do Par {
    let! s = Par.get(f) in
    let n = Str.length(&s) in
    let _ = Io.print(s) in
    Par.put(p)(n)
  }

let main(): int =
  do Par {
    --- A cell: its value is put at p and taken from f
    let! (p, f) = Par.var() in
    let! (q, g) = Par.var() in
    let! _ = Par.fork(printer(f)(q)) in
    --- The string moves to the computation that waits for it
    let! _ = Par.put(p)("computing\n") in
    let! r = pfib(35) in
    let! n = Par.get(g) in
    return! r + n
  }
  |> Par.run
```

The program prints `computing` and `9227475`. `SEQ_THREADS` says how many threads it uses, if not as many as there are processors. `Par.run` returns when the computation and all that it started are done. (This sample code also utilises that pipe operator |> syntax sugar, common to many ML-languages.)

## Building and Running

### Prerequisites

- OCaml (≥ 5.1)
- Dune build system
- Menhir parser generator
- Sedlex lexer generator
- stdint library (0.7.2)
- gcc or clang (for compiling .asm to executables)

### Build

```bash
dune build
```

### Run Compiler

```bash
$ dune exec bin/compile.exe -- --link mc/stdlib.mc examples/fibonacci.mc examples/fibonacci/fibonacci
$ cd examples/fibonacci
$ ./fibonacci 1000
817770325994397771
```

The general form is

```bash
$ dune exec bin/compile.exe -- [--link] <source>... <output>
```

Without `--link` the output is an assembly file. With `--link` it is an executable, and the assembly and object files are written next to it. Linking uses the driver in `aarch64_infrastructure`, so run the compiler from the repository root.

Several source files make up one program, in the order given. A file sees the files before it, and one of them defines `main` at its top level. A library is then a file with a module, and a program opens it:

```bash
$ dune exec bin/compile.exe -- --link library.mc myprogram.mc build/myprogram
```

```melcore
--- library.mc
module Library = struct
  let twice(n: int): int = n + n
end

--- myprogram.mc
open Library

let main(): int = twice(21)
```

Every file is type-checked, but only the definitions that `main` reaches are compiled, so an unused part of a library costs nothing in the executable.

A file can also include another one: `include Nat` stands for the items of the file `nat.mc` next to it. The standard library in `mc/` is put together this way. `mc/stdlib.mc` is a module `Stdlib` that includes `Nat`, `Option`, `Tuple`, `Pair`, `List` and `Vec`:

```bash
$ dune exec bin/compile.exe -- --link mc/stdlib.mc myprogram.mc build/myprogram
```

```
--- myprogram.mc
open Stdlib

let main(): int =
  Nat.to_int(Nat.add(Nat.of_int(40))(Nat.of_int(2)))
```

### Run Tests

```bash
# Test whole pipeline
$ dune exec bin/test_pipeline.exe

# Test the standard library
$ dune exec bin/test_stdlib.exe
```

## Tooling

### Language server

`dune build` also builds a language server, `_build/default/bin/lsp.exe`, which speaks the Language Server Protocol on its standard input and output. It reports the errors in the open `.mc` files: those of the type checker while a file is edited, and those of all checks of the compiler when it is opened or saved. It has no completion, hover or navigation.

A file is checked as the last file of a program that begins with the library files. These are given with `--lib`, relative to the directory that the server is started in:

```bash
$ _build/default/bin/lsp.exe --lib mc/stdlib.mc
```

An editor can name them instead when it starts the server, as `initializationOptions.libraries`, relative to the root of its workspace. A file that the libraries include, such as `mc/list.mc`, is checked as a part of them.

Any editor with a client for the protocol can use the server through this command, for files that end in `.mc`.

### Visual Studio Code

The extension in `editors/vscode` highlights `.mc` files, starts the language server for them, and highlights code blocks with the language `melcore` in Markdown files and in their preview. It is not in the marketplace. To install it from the repository, which needs Node.js:

```bash
$ cd editors/vscode
$ npm install
$ version=$(node -p "require('./package.json').version")
$ cp -R . ~/.vscode/sequent.melcore-$version
$ mv ~/.vscode/sequent.melcore-$version ~/.vscode/extensions/
```

VS Code reads a folder in `~/.vscode/extensions` as soon as it appears there, so the folder is moved in complete and not copied in file by file. Reload the window afterwards (`Developer: Reload Window`). To install the extension again after a change to it, raise the version in `package.json` first.

The extension starts the server if the settings say where it is. Both settings are relative to the workspace folder, and the path of the server can also be absolute. For this repository they go into `.vscode/settings.json`, a folder that is not under version control:

```json
{
  "melcore.server.path": "_build/default/bin/lsp.exe",
  "melcore.libraries": ["mc/stdlib.mc"]
}
```

Without `melcore.server.path`, files are highlighted only.

## Theoretical Background

This compiler is based on:
- [Grokking the sequent calculus](https://arxiv.org/pdf/2406.14719) 
- [Compiling classical sequent calculus to stock hardware](https://se.cs.uni-tuebingen.de/publications/schuster25compiling.pdf)
- [Compiling with classical connectives](https://arxiv.org/pdf/1907.13227)
- [Sequent calculus as a compiler intermediate language](https://pauldownen.com/publications/scfp_ext.pdf)
- [The simple essence of monomorphization](https://dl.acm.org/doi/epdf/10.1145/3720472)
- [Destination calculus: A Linear 𝜆−Calculus for Purely Functional Memory Writes](https://arxiv.org/pdf/2503.07489)

## Future Work

- [x] Improved garbage collection
- [x] Strings (bytes, in the library; literals)
- [x] Array support
- [x] Output to stdout, and calls of C functions on ints
- [x] Input, files, and printing of numbers
- [x] Module system
- [x] Sweeter syntax and inference
- [x] Nicer error messages
- [x] Language server (LSP)
- [x] Parallelism primitives

## License

GNU General Public License, version 2 (GPLv2).

