module

public import Pcs.Statement.Scheme

/-!
# The theorems of `pcs`

The end statements of the polynomial commitment scheme, one field of `Theorems` each, defined in
`Scheme.lean`. `pcs/Pcs.lean` proves `Theorems` (`Pcs.theorems_hold`) with Lean's
three axioms.
-/

@[expose] public section

namespace Pcs.Statement

/-- **The end theorems of the polynomial commitment scheme**, the stacked WHIR opening. -/
structure Theorems : Prop where
  /-- The stacked opening is knowledge sound, round by round, by list decoding (`Scheme.lean`). -/
  stackedOpeningSound : LeanVM.Protocol.Pcs.StackedOpeningSound
  /-- The honest prover's commitment and opening are accepted whatever the challenges, and the
  honest opening after any history whose only commitment is the honest root (`Scheme.lean`). -/
  stackedOpeningComplete : LeanVM.Protocol.Pcs.StackedOpeningComplete

end Pcs.Statement

end
