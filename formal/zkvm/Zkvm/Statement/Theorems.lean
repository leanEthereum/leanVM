module

public import Zkvm.Statement.ExecutableProver
public import Zkvm.Statement.CostMachine
public import Snark.Statement.Compiler.BcsBatch

/-!
# The theorems of `zkvm`

leanVM's end statements, one field of `Theorems` each, defined in `LeanVm.lean` and `ExecutableProver.lean`, for the extractor a cost-machine program computes (`CostMachine.lean`). leanVM is `LeanVM.leanVmArgument`, an instance of the Fiat-Shamir SNARK's generic argument (`Snark.Argument`, `snark/Snark/Statement/Compiler/Snark.lean`), and its knowledge soundness and completeness are the generic notions (`Snark.Argument.KnowledgeSound`, `Snark.Argument.completenessExperiment`) at leanVM's relation and bounds, proved from the generic theorems (`Snark.Statement.Theorems`, `snark/Snark/Statement/Theorems.lean`). Its security level (`leanVmSecurityLevel`) is the knowledge-soundness experiment read at `2^120` and `2^123` permutation calls: an adversary breaks knowledge soundness with probability at most `2^-4`, respectively below `1/2`. It is batch knowledge sound at the same bound (`leanVmBatchKnowledgeSoundness`): many proofs over one permutation, as a recursion tree's, cost one error term at the total count of permutation calls, not one per proof. `zkvm/Zkvm.lean` proves `Theorems` for the compiled extractor (`Zkvm.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Zkvm.Statement

open OracleComp in
/-- **The end theorems of leanVM**, for the extractor program, a cost-machine program
(`CostMachine.lean`), named at every use. -/
structure Theorems (leanVmKnowledgeExtractor : LeanVM.CostMachine.Program) : Prop where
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
  /-- **leanVM is batch knowledge sound** for the same extractor, at the same bound
  (`Snark.Argument.BatchKnowledgeSound`, `snark/Snark/Statement/Compiler/BcsBatch.lean`): an
  adversary that outputs a list of statements and proofs against one permutation, and pays for
  their verification, gets some proof accepted while the extractor, run on that pair and the
  common transcript, returns no valid execution within leanVM's limits with probability at most
  `knowledgeSoundnessBound Q`, `Q` counting its own permutation calls and the verifications'.
  So an adversary of `Q` calls of its own and at most `k` pairs breaks it with probability at
  most `knowledgeSoundnessBound (Q + k · 13708 · 2^30)`, leanVM's verifier making `13708` queries
  of at most `2^30` permutation calls each. Recursion needs this form: the proofs of a whole
  recursion tree share one permutation, and their error is one term at the tree's total count of
  permutation calls, independent of its depth, rather than one term per node. -/
  leanVmBatchKnowledgeSoundness :
    LeanVM.leanVmArgument.BatchKnowledgeSound
      (fun (x : LeanVM.ProgramAndInput) (execution : LeanVM.Semantics.Execution x.1) ↦
        LeanVM.Semantics.ValidExecution x.1 x.2 execution ∧ LeanVM.WithinLimits execution)
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor) LeanVM.knowledgeSoundnessBound ∧
    ∀ (adversary : OracleComp Common.RandomPermutationOracles
        (List (LeanVM.leanVmArgument.Statement × Iop.Proof))) (Q k : ℕ),
      Common.QueryCostAtMost adversary Common.permutationCallCost Q →
      (∀ ps ∈ support adversary, ps.length ≤ k) →
      Pr{let os ← LeanVM.leanVmArgument.batchKnowledgeExperiment adversary}[
          ∃ o ∈ os, o.accepted ∧ ¬ ∃ w, LeanVM.extractorComputedBy leanVmKnowledgeExtractor
            o.statement o.transcript o.proof = some w ∧
            LeanVM.Semantics.ValidExecution o.statement.1 o.statement.2 w ∧ LeanVM.WithinLimits w] ≤
        LeanVM.knowledgeSoundnessBound (Q + k * (13708 * 2 ^ 30))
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
