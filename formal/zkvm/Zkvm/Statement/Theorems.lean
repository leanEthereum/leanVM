module

public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CostMachine

/-!
# The theorems of `zkvm`

leanVM's end statements, one field of `Theorems` each, defined in `LeanVm.lean`, for the extractor
a cost-machine program computes (`CostMachine.lean`). `zkvm/Zkvm.lean` proves `Theorems` for the
compiled extractor (`Zkvm.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Zkvm.Statement

/-- **The end theorems of leanVM**, for the extractor program, a cost-machine program
(`CostMachine.lean`), named at every use. -/
structure Theorems (leanVmKnowledgeExtractor : LeanVM.CostMachine.Program) : Prop where
  /-- leanVM is knowledge sound for the extractor the program computes (`LeanVm.lean`). -/
  leanVmKnowledgeSoundness : LeanVM.KnowledgeSoundness
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- leanVM is complete for its honest prover, `LeanVM.Prover.prove`, on a statement, execution and
  rate an adversary querying `π` and `π⁻¹` chooses (`LeanVm.lean`). -/
  leanVmCompleteness : LeanVM.Completeness

end Zkvm.Statement

end
