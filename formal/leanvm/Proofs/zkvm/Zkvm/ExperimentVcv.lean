module

public import Security.LeanVm
public import Theory.Snark.Vcv
public import Theory.Zkvm.CompletenessChoice
public import Common.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanVM's end statements in VCVio

The statement's knowledge soundness and completeness (`Security/LeanVm.lean`) are over its own
random-permutation model (`Rpm.Comp`, probabilities in `Rat`). The proofs work in VCVio's, over
the oracles of `Common/RandomPermutation.lean` with bounds in `ℝ≥0∞`: here are the same notions
there, each named with the suffix `Vcv`, at leanVM's argument (`leanVmArgument`) through the
generic SNARK notions in VCVio (`Snark.Argument.KnowledgeSoundVcv`,
`Snark.Argument.completenessExperimentVcv`, `Theory/Snark/Vcv.lean`). `Zkvm/ExperimentRpm.lean`
proves the statement's forms from them.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics Iop Snark Common
open OracleComp OracleSpec
open scoped ENNReal

/-! ### Knowledge soundness -/

/-- **A straight-line extractor**, on VCVio's log (`StraightLineExtractor`'s). -/
abbrev StraightLineExtractorVcv : Type :=
  Snark.StraightLineExtractorVcv ProgramAndInput fun x ↦ Execution x.1

/-- **The knowledge-soundness bound** in `ℝ≥0∞` (`knowledgeSoundnessBound`'s). -/
noncomputable def knowledgeSoundnessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 + 5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Knowledge soundness in the random-permutation model**, in VCVio (`KnowledgeSoundness`'s). -/
def KnowledgeSoundnessVcv (extractor : StraightLineExtractorVcv) : Prop :=
  leanVmArgument.KnowledgeSoundVcv
    (fun (x : ProgramAndInput) (execution : Execution x.1) ↦
      ValidExecution x.1 x.2 execution ∧ WithinLimits execution)
    extractor knowledgeSoundnessBoundVcv

/-! ### Completeness -/

/-- A completeness adversary in the random-permutation model, in VCVio
(`CompletenessAdversary`'s): it chooses a statement, an execution and a rate. -/
abbrev CompletenessAdversaryVcv : Type := OracleComp RandomPermutationOracles CompletenessChoice

/-- The adaptive completeness bound in `ℝ≥0∞` (`completenessBound`'s). -/
noncomputable def completenessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508

/-- **Completeness for the prover `P`**, in VCVio (`CompletenessFor`'s). -/
def CompletenessForVcv (P : ProverScript) : Prop :=
  ∀ (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program) (ρ : ℕ),
    ValidExecution program input execution → WithinLimits execution →
    execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Pr{let v ← leanVmArgument.completenessExperimentVcv (P program input execution ρ)
        (program, input) (2 ^ 35)}[v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Completeness in the random-permutation model**, in VCVio (`Completeness`'s). -/
def CompletenessVcv : Prop :=
  ∀ P : ProverScript, IsHonest P → CompletenessForVcv P

end LeanVM

end
