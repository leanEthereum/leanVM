/-
  LeanVM.Protocol.Field

  The proof system's columns over leanVM's fields, and the size of the challenge field.
-/

module

public import LeanVM.Parameters.Field
public import LeanVM.Protocol.ToArkLib.InnerProduct

/-!
# Fields for the proof system

leanVM's columns take values in `K` and its challenges in `E`, the quadratic extension of `K`
(`LeanVM.Parameters.Field`).

* `Column n`: the value table of a `K`-multilinear on `n` variables, the stack's content.
* `card_E`: `Fintype.card E = 2^128`, the one cardinality fact every error bound rewrites with.

The instances that make them usable by ArkLib's oracle-reduction framework, the uniform samplers
and the inner-product oracle on a column, are in `LeanVM.Protocol.FieldOracle`.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly

@[expose] public section

/-! ## Columns -/

/-- A column of height `2^n`: the values of a `K`-multilinear on the cube, low bit first. A
structure rather than an abbreviation so that its oracle interface (`innerProductOracle`) does not
overlap ArkLib's position-query interface on `Vector`. -/
structure Column (n : ℕ) where
  /-- The value table, CompPoly's hypercube representation. -/
  values : CMlPolynomialEval K n

/-- `|E| = 2^128`: the size of the challenge space in every error bound. -/
theorem card_E : Fintype.card E = 2 ^ 128 := E.card

end
end LeanVM.Protocol
