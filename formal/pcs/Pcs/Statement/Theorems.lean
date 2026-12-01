module

public import Pcs.Statement.StackedWhir
public import Pcs.Statement.RingReduction
public import Pcs.Statement.StackedWhirAgrees

/-!
# The theorems of `pcs`

The end statements of the polynomial commitment scheme, one field of `Theorems` each, defined in
`Scheme.lean`, `StackedWhir.lean`, `StackedWhirAgrees.lean` and `RingReduction.lean`. `pcs/Pcs.lean`
proves `Theorems` (`Pcs.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Pcs.Statement

/-- **The end theorems of the polynomial commitment scheme**, the stacked WHIR opening and ring
switching. -/
structure Theorems : Prop where
  /-- The stacked opening is knowledge sound, round by round, by list decoding (`Scheme.lean`). -/
  stackedOpeningSound : Pcs.StackedOpeningSound
  /-- The honest prover's commitment and opening are accepted whatever the challenges, and the
  honest opening after any history whose only commitment is the honest root (`Scheme.lean`). -/
  stackedOpeningComplete : Pcs.StackedOpeningComplete
  /-- Stacked WHIR meets `iop`'s polynomial commitment interface: for some level-0 threshold, list
  bound and opening extractor it is sound (`PolyCommitment.Sound`), a scheme in WHIR's sense with
  its list decoder (`PolyCommitment.PaperSound`), and its opening is a cut before a final query of
  error `2^-127` (`OpeningCut.Sound`) (`StackedWhir.lean`). -/
  stackedWhirSound : Pcs.StackedWhirSound
  /-- Stacked WHIR is complete (`PolyCommitment.Complete`) at every level-0 threshold, list bound
  and opening extractor (`StackedWhir.lean`). -/
  stackedWhirComplete : Pcs.StackedWhirComplete
  /-- Ring switching is a sound claim reduction from 64 slice claims on a column to one weighted
  claim, with error `2^-13 · (2/|E| + τ)` for the follower's allowance `τ` (`RingReduction.lean`). -/
  ringSwitchSound : Pcs.RingSwitchSound
  /-- Ring switching is complete: the honest script reaches a weighted claim that holds wherever
  the slice claims hold (`RingReduction.lean`). -/
  ringSwitchComplete : Pcs.RingSwitchComplete
  /-- Stacked WHIR's extractor agrees with its list decoder on the opening's good runs, at every
  threshold, list bound and extractor meeting pcs's contract: the form the transfer of knowledge
  soundness from WHIR's extractor consumes (`StackedWhirAgrees.lean`). -/
  stackedWhirAgrees : Pcs.StackedWhirAgrees
  /-- Stacked WHIR is ready for WHIR's compiler with its extractor, at every threshold, list bound
  and extractor meeting pcs's contract: the scheme the SNARK of a polynomial IOP in WHIR's terms
  consumes (`StackedWhirAgrees.lean`). -/
  stackedWhirPaperReady : Pcs.StackedWhirPaperReady

end Pcs.Statement

end
