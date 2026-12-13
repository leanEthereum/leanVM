module

public import Security.LeanVm
public import Theory.Snark.Compiler.BcsBatch
public import Mathlib.Data.Rat.Cast.Order

/-!
# Corollaries of leanVM's end theorems

End statements that follow from leanVM's end theorems (`Zkvm.Statement.Theorems`, `Security/LeanVm.lean`) alone: batch knowledge soundness at the same bound (`Snark.Argument.BatchKnowledgeSound`, `leanvm/Theory/Snark/Compiler/BcsBatch.lean`). `leanvm/Proofs/zkvm/Zkvm.lean` proves `Zkvm.corollaries_of_theorems`, that `Theorems` implies `Corollaries` for the same extractor program, and `Zkvm.corollaries_hold`. A reviewer who trusts `Theorems` need not read this file.
-/

@[expose] public section

namespace Zkvm.Statement

open OracleComp in
/-- **The corollaries of leanVM's end theorems**, for the extractor program of `Theorems`, named at
every use. -/
structure Corollaries (leanVmKnowledgeExtractor : Cost.Machine.Program) : Prop where
  /-- **leanVM is batch knowledge sound** for the extractor the program computes, at the bound of
  `leanVmKnowledgeSoundness` (`Snark.Argument.BatchKnowledgeSound`, in VCVio: the bound read in
  `ℝ≥0∞`, the extractor on VCVio's log, `Snark.StraightLineExtractor.toVcv`): an adversary that
  outputs a list of statements and proofs against one permutation, and pays for their verification,
  gets some proof accepted while the extractor, run on that pair and the common transcript, returns
  no valid execution within leanVM's limits with probability at most `knowledgeSoundnessBound Q`, `Q`
  counting its own permutation calls and the verifications'. The transcript the extractor reads
  (`o.transcript`) is the whole run's: the adversary's queries and every verifier's permutation
  queries across the `k` pairs, not only those of its pair. So an adversary of `Q` calls of its own
  and at most `k` pairs breaks it with probability at most
  `knowledgeSoundnessBound (Q + k · 13776 · 2^30)`, leanVM's verifier making `13776` queries of at
  most `2^30` permutation calls each. Recursion needs this form: the proofs of a whole recursion
  tree share one permutation, and their error is one term at the tree's total count of
  permutation calls, independent of its depth, rather than one term per node. -/
  leanVmBatchKnowledgeSoundness :
    LeanVM.leanVmArgument.BatchKnowledgeSound
      (fun (x : LeanVM.ProgramAndInput) (execution : LeanVM.Semantics.Execution x.1) ↦
        LeanVM.Semantics.ValidExecution x.1 x.2 execution ∧ LeanVM.WithinLimits execution)
      (Snark.StraightLineExtractor.toVcv (LeanVM.extractorComputedBy leanVmKnowledgeExtractor))
      (fun Q ↦ ENNReal.ofReal (LeanVM.knowledgeSoundnessBound Q : ℝ)) ∧
    ∀ (adversary : OracleComp Common.RandomPermutationOracles
        (List (LeanVM.leanVmArgument.Statement × Iop.Proof))) (Q k : ℕ),
      Common.QueryCostAtMost adversary Common.permutationCallCost Q →
      (∀ ps ∈ support adversary, ps.length ≤ k) →
      Pr{let os ← LeanVM.leanVmArgument.batchKnowledgeExperiment adversary}[
          ∃ o ∈ os, o.accepted ∧ ¬ ∃ w, Snark.StraightLineExtractor.toVcv
            (LeanVM.extractorComputedBy leanVmKnowledgeExtractor) o.statement o.transcript o.proof =
              some w ∧
            LeanVM.Semantics.ValidExecution o.statement.1 o.statement.2 w ∧ LeanVM.WithinLimits w] ≤
        ENNReal.ofReal (LeanVM.knowledgeSoundnessBound (Q + k * (13776 * 2 ^ 30)) : ℝ)

end Zkvm.Statement

end
