module

public import Zkvm.Statement.ExecutableProver
public import Zkvm.Statement.CostMachine

/-!
# The theorems of `zkvm`

leanVM's end statements, one field of `Theorems` each, defined in `LeanVm.lean` and `ExecutableProver.lean`, for the extractor a cost-machine program computes (`CostMachine.lean`). leanVM is `LeanVM.leanVmArgument`, an instance of the Fiat-Shamir SNARK's generic argument (`Snark.Argument`, `snark/Snark/Statement/Compiler/Snark.lean`), and its knowledge soundness and completeness are the generic notions (`Snark.Argument.KnowledgeSound`, `Snark.Argument.completenessExperiment`) at leanVM's relation and bounds, proved from the generic theorems (`Snark.Statement.Theorems`, `snark/Snark/Statement/Theorems.lean`). `zkvm/Zkvm.lean` proves `Theorems` for the compiled extractor (`Zkvm.theorems_hold`) with Lean's three axioms.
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
  /-- The executable prover, `LeanVM.Prover.prove`, is its script compiled
  (`ExecutableProver.lean`). -/
  proveRunsExecutableScript : LeanVM.ProveRunsExecutableScript

end Zkvm.Statement

end
