/-
  Snark.Piop.Field

  The proof system's columns over its fields, and the size of the challenge field.
-/

module

public import Common.FieldBits
public import Spec.Iop.StackClaim
public import Theory.Iop.Stack
public import Iop.Bridges.ToArkLib.InnerProduct

/-!
# Fields for the proof system

Columns take values in `K` and challenges in `E`, the quadratic extension of `K`
(`Common.Field`). This module gathers what the proof system reads of them:

* `Column n`: the value table of a `K`-multilinear on `n` variables, the stack's content
  (`Theory.Iop.Stack`).
* `card_E`: `Fintype.card E = 2^128`, the one cardinality fact every error bound rewrites with
  (`Common.Field`).
* `Weight E n` and `eqWeight`: the queries of the inner-product oracle
  (`Iop.Bridges.ToArkLib.InnerProduct`).

The instances that make them usable by ArkLib's oracle-reduction framework, the uniform samplers
and the inner-product oracle on a column, are in `Snark.Piop.FieldOracle`.
-/
