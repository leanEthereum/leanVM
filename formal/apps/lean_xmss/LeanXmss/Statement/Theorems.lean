module

public import LeanXmss.Statement.LeanXmss

/-!
# The theorems of `lean_xmss`

leanXMSS's end statement, the field of `Theorems`, defined in `LeanXmss.lean`.
`apps/lean_xmss/XmssSecurity.lean` proves `Theorems` (`LeanXmss.theorems_hold`) with Lean's three
axioms.
-/

@[expose] public section

namespace LeanXmss.Statement

/-- **The end theorem of leanXMSS.** -/
structure Theorems : Prop where
  /-- leanXMSS is strongly unforgeable, for one key (`LeanXmss.lean`). -/
  leanXmssStronglyUnforgeable : LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeable

end LeanXmss.Statement

end
