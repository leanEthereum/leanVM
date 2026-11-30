module

public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CostMachine
public import Pcs.Statement.Scheme

/-!
# The theorems of `zkvm`

leanVM's end statements, one field of `Theorems` each, defined in `LeanVm.lean`, for the extractor
a cost-machine program computes (`CostMachine.lean`). leanVM's knowledge soundness and completeness
are instances of the Fiat-Shamir SNARK's generic theorems (`Snark.Statement.Theorems`,
`snark/Snark/Statement/Theorems.lean`). `zkvm/Zkvm.lean` proves `Theorems` for the compiled
extractor (`Zkvm.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Zkvm.Statement

/-- **The end theorems of leanVM**, for the extractor program, a cost-machine program
(`CostMachine.lean`), named at every use. -/
structure Theorems (leanVmKnowledgeExtractor : LeanVM.CostMachine.Program) : Prop where
  /-- leanVM is knowledge sound for the extractor the program computes (`LeanVm.lean`). -/
  leanVmKnowledgeSoundness : LeanVM.KnowledgeSoundness
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- leanVM is complete for every honest prover: Fiat-Shamir compilation keeps perfect
  interactive completeness (`LeanVm.lean`). -/
  leanVmCompleteness : LeanVM.Completeness
  /-- The executable prover's script, `LeanVM.Prover.executableScript`, is honest (`LeanVm.lean`). -/
  executableProverHonest : LeanVM.IsHonest LeanVM.Prover.executableScript
  /-- The executable prover, `LeanVM.Prover.prove`, is its script compiled (`LeanVm.lean`). -/
  proveRunsExecutableScript : LeanVM.ProveRunsExecutableScript

end Zkvm.Statement

end
