module

public import LeanVM.Pcs.Complete.ZkExperiment
import Common.QueryCost

/-!
# The experiments of the zero-knowledge layout, read in VCVio

The statement's experiment (`zkCompletenessExperiment`), the refusal experiment
(`zkRefusalExperiment`) and the cut experiment (`zkTicketOf`, then `honestV`) are each the
adversary's choice followed by `zkInnerS`, `zkInnerR`, `zkInnerC`, three computations with the
same first parts. The adversary's side of the cut makes at most `Q + 2 · 2^41 + 2^60` calls of
`π` and `π⁻¹`.
-/

-- WORK IN PROGRESS: remove this option with the last `sorry` of the file.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Prover (Committed)
open LeanPcs.Natural
open OracleComp OracleSpec
open scoped ENNReal

/-- **The statement's experiment, read in VCVio**: the choice, then `zkInnerS`. -/
theorem toOracleComp_zkExperiment (adversary : ZkCompletenessAdversary) :
    Rpm.toOracleComp (zkCompletenessExperiment adversary) =
      Rpm.toOracleComp adversary >>= fun choice ↦
        (fun x : Bool × Bool × Bool ↦ (⟨decide (ZkValid choice.n choice.logInvRate), x.1, x.2.1,
          x.2.2⟩ : ZkCompletenessOutcome)) <$> zkInnerS choice := by
  sorry

/-- **The refusal experiment, read in VCVio**: the choice, then `zkInnerR`. -/
theorem toOracleComp_zkRefusal (adversary : ZkCompletenessAdversary) :
    Rpm.toOracleComp (zkRefusalExperiment adversary) =
      Rpm.toOracleComp adversary >>= fun choice ↦
        (fun x : Bool × Bool ↦ (decide (ZkValid choice.n choice.logInvRate), x.1, x.2)) <$>
          zkInnerR choice := by
  sorry

/-- **The cut experiment, read in VCVio**: the choice, then `zkInnerC`. -/
theorem zkTicket_eq (adversary : ZkCompletenessAdversary) :
    (Rpm.toOracleComp (zkTicketOf adversary) >>= fun t ↦ (fun v ↦ (t.shape, v)) <$> honestM t) =
      Rpm.toOracleComp adversary >>= fun choice ↦ zkInnerC choice := by
  sorry

/-- **The adversary's side makes at most `Q + 2 · 2^41 + 2^60` calls of `π` and `π⁻¹`**: the
adversary's, those of the commitments tried and the opening's. -/
theorem queryCost_zkTicketOf {adversary : ZkCompletenessAdversary} {Q : Nat}
    (h : adversary.CallsAtMost Q) :
    Common.QueryCostAtMost (Rpm.toOracleComp (zkTicketOf adversary)) Common.permutationCallCost
      (Q + (zkAttempts * 2 ^ 41 + 2 ^ 60)) := by
  sorry

end LeanPcs.Complete

end
