module

public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CostMachine

/-!
# The theorems of `zkvm`

leanVM's end statements, one field of `Theorems` each, defined in `LeanVm.lean`, for the extractor a cost-machine program computes (`CostMachine.lean`). leanVM is `LeanVM.leanVmArgument`, an instance of the Fiat-Shamir SNARK's generic argument (`Snark.Argument`, `snark/Snark/Statement/Compiler/Snark.lean`), and its knowledge soundness and completeness are the generic notions (`Snark.Argument.KnowledgeSound`, `Snark.Argument.completenessExperiment`) at leanVM's relation and bounds, proved from the generic theorems (`Snark.Statement.Theorems`, `snark/Snark/Statement/Theorems.lean`). Its security level (`leanVmSecurityLevel`) is the knowledge-soundness experiment read at `2^120` and `2^123` permutation calls: an adversary breaks knowledge soundness with probability at most `2^-4`, respectively below `1/2`. Its batch knowledge soundness at the same bound follows from these fields (`Zkvm.Statement.Corollaries`, `Corollaries.lean`). `zkvm/Zkvm.lean` proves `Theorems` for the compiled extractor (`Zkvm.theorems_hold`) with Lean's three axioms. The executable prover's theorems are `executable`'s (`Executable.Statement.Theorems`, `executable/Executable/Statement/Theorems.lean`).
-/

@[expose] public section

namespace Zkvm.Statement

open OracleComp in
/-- **The end theorems of leanVM**, for the extractor program, a cost-machine program
(`CostMachine.lean`), named at every use. -/
structure Theorems (leanVmKnowledgeExtractor : Cost.Machine.Program) : Prop where
  /-- leanVM is knowledge sound for the extractor the program computes (`LeanVm.lean`). -/
  leanVmKnowledgeSoundness : LeanVM.KnowledgeSoundness
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- **leanVM's security level**, for the same extractor: in the knowledge-soundness experiment,
  an adversary of at most `2^120` permutation calls makes the verifier accept while the extractor
  returns no valid execution within leanVM's limits with probability at most `2^-4`, and one of at
  most `2^123` calls with probability below `1/2` (`LeanVm.lean`: `knowledgeSoundnessBound` at
  those counts). -/
  leanVmSecurityLevel :
    (∀ adversary : Snark.Adversary LeanVM.leanVmArgument.Statement,
      Common.QueryCostAtMost adversary Common.permutationCallCost (2 ^ 120) →
      Pr{let o ← LeanVM.leanVmArgument.knowledgeExperiment adversary}[
          o.accepted ∧ ¬ ∃ w, LeanVM.extractorComputedBy leanVmKnowledgeExtractor o.statement
            o.transcript o.proof = some w ∧
            LeanVM.Semantics.ValidExecution o.statement.1 o.statement.2 w ∧ LeanVM.WithinLimits w] ≤
        (2 : ENNReal)⁻¹ ^ 4) ∧
    (∀ adversary : Snark.Adversary LeanVM.leanVmArgument.Statement,
      Common.QueryCostAtMost adversary Common.permutationCallCost (2 ^ 123) →
      Pr{let o ← LeanVM.leanVmArgument.knowledgeExperiment adversary}[
          o.accepted ∧ ¬ ∃ w, LeanVM.extractorComputedBy leanVmKnowledgeExtractor o.statement
            o.transcript o.proof = some w ∧
            LeanVM.Semantics.ValidExecution o.statement.1 o.statement.2 w ∧ LeanVM.WithinLimits w] <
        (2 : ENNReal)⁻¹)
  /-- leanVM is complete for every honest prover: Fiat-Shamir compilation keeps perfect
  interactive completeness (`LeanVm.lean`). -/
  leanVmCompleteness : LeanVM.Completeness

end Zkvm.Statement

end
