/-
  Zkvm.EndToEnd.BatchSoundness

  leanVM's batch knowledge soundness: many statements and proofs against one permutation, at the
  single proof's bound.
-/

module

public import Zkvm.EndToEnd.LeanVMRpmAS
public import Zkvm.Prover.Complete
public import Snark.Compiler.Bcs.Batch

/-!
# leanVM's batch knowledge soundness

* `batchKnowledgeSoundness_of_knowledgeSoundness`: an extractor for which leanVM is knowledge sound (in VCVio, `KnowledgeSoundnessVcv`) makes it batch knowledge sound at the same bound (`Snark.Argument.batchKnowledgeSound_of_knowledgeSound`), the bound read at the count of permutation calls the adversary and the verifications make together.
* `batchKnowledgeSoundness_pairs`: so an adversary of `Q` calls of its own with at most `k` pairs is within the bound at `Q + k · 13776 · 2^30` (`Snark.Argument.BatchKnowledgeSound.le_of_pairs`): leanVM's seeding is valid (`leanVmSeeding_valid`) and its verifier program costs at most `leanVmCost` quarters of a call (`Prover.resources_leanVmProgram`), `13776` queries of at most `2^30` calls each (`fsVerifierCalls_leanVmCost`).
-/

namespace LeanVM

open LeanVM.Semantics Snark OracleComp
open scoped ENNReal

@[expose] public section

/-- **leanVM is batch knowledge sound** for every extractor for which it is knowledge sound, at the
same bound. -/
theorem batchKnowledgeSoundness_of_knowledgeSoundness {extractor : StraightLineExtractorVcv}
    (h : KnowledgeSoundnessVcv extractor) :
    leanVmArgument.BatchKnowledgeSound
      (fun (x : ProgramAndInput) (execution : Execution x.1) ↦
        ValidExecution x.1 x.2 execution ∧ WithinLimits execution)
      extractor knowledgeSoundnessBoundVcv :=
  Argument.batchKnowledgeSound_of_knowledgeSound leanVmArgument h

/-- **A batch adversary of `Q` calls of its own and at most `k` pairs** breaks leanVM's batch
knowledge soundness with probability at most the bound at `Q + k · 13776 · 2^30`. -/
theorem batchKnowledgeSoundness_pairs {extractor : StraightLineExtractorVcv}
    (h : KnowledgeSoundnessVcv extractor)
    (adversary : OracleComp Common.RandomPermutationOracles
      (List (leanVmArgument.Statement × Iop.Proof)))
    {Q k : ℕ} (hA : Common.QueryCostAtMost adversary Common.permutationCallCost Q)
    (hk : ∀ ps ∈ support adversary, ps.length ≤ k) :
    Pr{let os ← leanVmArgument.batchKnowledgeExperiment adversary}[
        ∃ o ∈ os, o.accepted ∧ ¬ ∃ w, extractor o.statement o.transcript o.proof = some w ∧
          ValidExecution o.statement.1 o.statement.2 w ∧ WithinLimits w] ≤
      knowledgeSoundnessBoundVcv (Q + k * (13776 * 2 ^ 30)) := by
  have hb := Argument.BatchKnowledgeSound.le_of_pairs leanVmArgument
    (batchKnowledgeSoundness_of_knowledgeSoundness h) leanVmSeeding_valid
    (fun x ↦ Prover.resources_leanVmProgram x.1 (publicInputDigest x.2)) adversary hA hk
  rw [fsVerifierCalls_leanVmCost] at hb
  exact hb

end
end LeanVM
