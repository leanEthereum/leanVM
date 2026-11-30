module

public import Pcs.Statement.StackedWhir

/-!
# The theorems of `pcs`

The end statements of the polynomial commitment scheme, one field of `Theorems` each, defined in
`Scheme.lean` and `StackedWhir.lean`. `pcs/Pcs.lean` proves `Theorems` (`Pcs.theorems_hold`) with
Lean's three axioms.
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
  /-- Stacked WHIR meets `iop`'s polynomial commitment interface: for some level-0 threshold, list
  bound and opening extractor it is sound (`PolyCommitment.Sound`), a scheme in WHIR's sense with
  its list decoder (`PolyCommitment.PaperSound`), and its opening is a cut before a final query of
  error `2^-127` (`OpeningCut.Sound`) (`StackedWhir.lean`). -/
  stackedWhirSound : LeanVM.Protocol.Pcs.StackedWhirSound
  /-- Stacked WHIR is complete (`PolyCommitment.Complete`) at every level-0 threshold, list bound
  and opening extractor (`StackedWhir.lean`). -/
  stackedWhirComplete : LeanVM.Protocol.Pcs.StackedWhirComplete

end Pcs.Statement

end
