module

public import Theory.Executable.AdaptiveCompleteness
public import Zkvm.ExperimentRpm
public import Executable.FiatShamir.WithHashProver
public import Common.Probability

/-!
# leanVM's adaptive completeness in VCVio

`Theory/Executable/AdaptiveCompleteness.lean` states adaptive completeness over the statement's
model (`Rpm.Comp`, run by `Rpm.run`, probabilities in `Rat`); the proofs work in VCVio's. Here are
the same experiment and statement there (`adaptiveCompletenessExperimentVcv`,
`AdaptiveCompletenessVcv`, the bound `completenessBoundVcv` in `ℝ≥0∞`), and the bridge
(`adaptiveCompleteness_iff_vcv`): the executable prover and the verifier over the statement's `π`,
read in VCVio, are them over VCVio's (`toOracleComp_prove`, `toOracleComp_proveAndVerify`), so the
experiment read in VCVio and run is VCVio's (`adaptiveCompletenessExperiment_eq`), and the bound
in `Rat` is VCVio's in `ℝ≥0∞` (`completenessBound_eq`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics Iop
open Common (RandomPermutationOracles)

/-! ## The experiment in VCVio -/

/-- **The completeness experiment in VCVio** (`adaptiveCompletenessExperiment`'s): the
adversary's choice, then the honest prover (`LeanVM.Prover.prove`, `2^35` nonces per proof of
work) on it and the verifier's verdict on its proof (`proveAndVerify`), all over the same `π`, the
whole game run against the lazily sampled permutation. -/
noncomputable def adaptiveCompletenessExperimentVcv (adversary : CompletenessAdversaryVcv) :
    ProbComp (CompletenessChoice × Bool) :=
  Common.runWithRandomPermutation do
    let choice ← adversary
    let accepted ← proveAndVerify Common.queryPermutation choice.program choice.input
      (Prover.prove Common.queryPermutation choice.program choice.input choice.execution choice.ρ
        (2 ^ 35))
    return (choice, accepted)

/-- **Adaptive completeness in VCVio** (`AdaptiveCompleteness`'s), the bound in `ℝ≥0∞`. -/
def AdaptiveCompletenessVcv : Prop :=
  ∀ (adversary : CompletenessAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← adaptiveCompletenessExperimentVcv adversary}[
        outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv Q

/-! ## The prover and the verifier over the statement's `π` -/

/-- **The executable prover over the statement's `π`, read in VCVio, is the prover over VCVio's**:
both are the prover with the two calls, answered over `π`. -/
theorem toOracleComp_prove (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : ℕ) :
    Rpm.toOracleComp (Prover.prove Rpm.queryPermutation prog input t ρ fuel) =
      Prover.prove Common.queryPermutation prog input t ρ fuel := by
  have h : Prover.prove Rpm.queryPermutation prog input t ρ fuel =
      simulateQ Snark.keccakCallsOverRpm (proverWithHash prog input t ρ fuel) := by
    rw [Prover.prove_eq_withHash, proverWithHash, simulateQ_proveWithHash]; rfl
  have h' : Prover.prove Common.queryPermutation prog input t ρ fuel =
      simulateQ Snark.keccakCallsOverQueryPermutation (proverWithHash prog input t ρ fuel) := by
    rw [Prover.prove_eq_withHash, proverWithHash, simulateQ_proveWithHash]; rfl
  rw [h, Snark.toOracleComp_simulateQ, Snark.toOracleComp_keccakCallsOverRpm, ← h']

/-- A prover then the verifier, read in VCVio. -/
theorem toOracleComp_proveAndVerify (prog : LeanIsaProgram) (input : PublicInput)
    (prover : Rpm.Comp (Option Proof)) :
    Rpm.toOracleComp (proveAndVerify Rpm.queryPermutation prog input prover) =
      proveAndVerify Common.queryPermutation prog input (Rpm.toOracleComp prover) := by
  simp only [proveAndVerify, Rpm.toOracleComp_bind]
  refine bind_congr fun r ↦ ?_
  cases r with
  | none => rfl
  | some proof => exact toOracleComp_leanVmVerifier prog input proof

/-! ## The statement's adaptive completeness is VCVio's -/

/-- **The statement's experiment, read in VCVio and run, is VCVio's.** -/
theorem adaptiveCompletenessExperiment_eq (adversary : CompletenessAdversary) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (adaptiveCompletenessExperiment adversary)) =
      adaptiveCompletenessExperimentVcv (Rpm.toOracleComp adversary) := by
  rw [adaptiveCompletenessExperimentVcv]
  refine congrArg Common.runWithRandomPermutation ?_
  rw [adaptiveCompletenessExperiment, Rpm.toOracleComp_bind]
  refine bind_congr fun c ↦ ?_
  simp only [Rpm.toOracleComp_bind, toOracleComp_proveAndVerify, toOracleComp_prove,
    Rpm.toOracleComp_pure]

/-- **The statement's adaptive completeness is VCVio's.** -/
theorem adaptiveCompleteness_iff_vcv : AdaptiveCompleteness ↔ AdaptiveCompletenessVcv := by
  rw [AdaptiveCompletenessVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff,
    Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q), adaptiveCompletenessExperiment_eq,
    ← completenessBound_eq]

end LeanVM

end
