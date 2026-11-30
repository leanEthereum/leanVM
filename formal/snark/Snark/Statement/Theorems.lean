module

public import Snark.Statement.LeanVm
public import Snark.Statement.CostMachine

/-!
# The theorems of `snark`

leanVM's end statements, one field of `Theorems` each, defined in `LeanVm.lean`, for the extractor
a cost-machine program computes (`CostMachine.lean`). `snark/Snark.lean` proves `Theorems` for the
compiled extractor (`Snark.theorems_hold`) with Lean's three axioms. `statement.tex` states each
in mathematics, with what it does not give.
-/

@[expose] public section

namespace Snark.Statement

/-- **The end theorems of leanVM**, for the extractor program, a cost-machine program
(`CostMachine.lean`), named at every use. -/
structure Theorems (leanVmKnowledgeExtractor : LeanVM.Cost.MachineProgram) : Prop where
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

end Snark.Statement

end
