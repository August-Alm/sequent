(**
  module: Melcore.Types
  description: Type system of the Melcore language.

  It incorporates the following features:
  - Polarity (positive/negative) to distinguish data and codata types
  - Higher-kinded types
  - Generalized algebraic data types
  - Generalized algebraic codata types
  - Algebraic data types automatically promoted to the kind level
*)

open Common.Types
open Common.Uses

module MelcoreBase = struct
  type polarity = Typ
  let eq_polarity _ _ = true
  let data_polarity = Typ
  let code_polarity = Typ
  let polarities = [Typ]

  (* Melcore has no consumers: a chiral type is just a type *)
  type 'a chiral = 'a
  let chiral_map f x = f x
  let strip_chirality x = x
  let mk_producer x = x
  let mk_consumer x = x
  let is_producer _ = true
  let is_consumer _ = true
end

module MelcoreTypes = struct
  open Common.Identifiers
  include TypeSystem(MelcoreBase)

  let lack_ctor =
    let a = Ident.mk "a" in
    let b = Ident.mk "b" in
    { name = Prim.lack_ctor_sym
    ; quantified =
      [ (a, Base MelcoreBase.Typ)
      ; (b, Base MelcoreBase.Typ)
      ]
    ; existentials = []
    ; argument_types = [ prd (TVar a); prd (TVar b) ]
    ; main = Sgn (Prim.lack_sym, [TVar a; TVar b])
    ; original_index = 0
    }
  
  let lack_dec =
    { name = Prim.lack_sym
    ; data_sort = Data
    ; usage = Lin
    ; param_kinds = [Base MelcoreBase.Typ; Base MelcoreBase.Typ]
    ; type_args = []  (* Uninstantiated *)
    ; xtors = [lack_ctor]
    }

  let lack_sgn a b = Sgn (Prim.lack_sym, [a; b])

  let empty_context =
    let ctx = Option.get (add_declaration empty_context unit_dec) in
    Option.get (add_declaration ctx lack_dec)

end