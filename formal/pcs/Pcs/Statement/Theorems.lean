module

public import Pcs.Statement.Scheme
public import Pcs.Statement.Piop

/-!
# The theorems of `pcs`

The end statements of the polynomial commitment scheme, one field of `Theorems` each, defined in
`Scheme.lean` and `Piop.lean`. `pcs/Pcs.lean` proves `Theorems` (`Pcs.theorems_hold`) with Lean's
three axioms.
-/

@[expose] public section

namespace Pcs.Statement

/-- **The end theorems of the polynomial commitment scheme**, the stacked WHIR opening, and the
compiler of a polynomial IOP on one stack with it. -/
structure Theorems : Prop where
  /-- The stacked opening is knowledge sound, round by round, by list decoding (`Scheme.lean`). -/
  stackedOpeningSound : LeanVM.Protocol.Pcs.StackedOpeningSound
  /-- The honest prover's commitment and opening are accepted whatever the challenges, and the
  honest opening after any history whose only commitment is the honest root (`Scheme.lean`). -/
  stackedOpeningComplete : LeanVM.Protocol.Pcs.StackedOpeningComplete
  /-- A polynomial IOP on one stack, knowledge sound as a reduction, compiles with any sound
  stacked opening to a verifier knowledge sound from the root (`Piop.lean`). -/
  piopCompiledSound : LeanVM.Protocol.Pcs.Piop.CompiledKnowledgeSound
  /-- A complete reduction compiles with the complete stacked opening to a complete verifier
  (`Piop.lean`). -/
  piopCompiledComplete : LeanVM.Protocol.Pcs.Piop.CompiledComplete

end Pcs.Statement

end
