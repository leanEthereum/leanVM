module

public import LeanDa.Statement.LeanDa

/-!
# The theorems of `lean_da`

LeanDA's end statements, one field of `Theorems` each, defined in `LeanDa.lean`.
`apps/lean_da/LeanDa.lean` proves `Theorems` (`LeanDa.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace LeanDa.Statement

/-- **The end theorems of LeanDA.** -/
structure Theorems : Prop where
  /-- LeanDA is complete, for every `π` (`LeanDa.lean`). -/
  leanDaComplete : LeanDa.LeanDaComplete
  /-- LeanDA is position binding (`LeanDa.lean`). -/
  leanDaPositionBinding : LeanDa.LeanDaPositionBinding
  /-- LeanDA's membership test is sound (`LeanDa.lean`). -/
  leanDaMembershipSound : LeanDa.LeanDaMembershipSound

end LeanDa.Statement

end
