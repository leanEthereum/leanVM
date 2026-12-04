module

public import Sphincs.Statement.LeanSphincs

/-!
# The theorems of `lean_sphincs`

leanSPHINCS's end statement, the field of `Theorems`, defined in `LeanSphincs.lean`.
`apps/lean_sphincs/Sphincs.lean` proves `Theorems` (`Sphincs.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Sphincs.Statement

/-- **The end theorem of leanSPHINCS.** -/
structure Theorems : Prop where
  /-- leanSPHINCS is strongly unforgeable, for one key (`LeanSphincs.lean`). -/
  leanSphincsStronglyUnforgeable : Sphincs.LeanSphincsStronglyUnforgeable

end Sphincs.Statement

end
