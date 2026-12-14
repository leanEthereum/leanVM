module

public import Security.LeanVmSoundness
public import Security.LeanVmCompleteness
public import Common.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# leanVM's experiments in VCVio

The statement's experiments (`Security/LeanVmSoundness.lean`, `LeanVmCompleteness.lean`, `CostMachine.lean`)
are over its own model (`Rpm.Comp`, probabilities in `Rat`). The proofs work in VCVio's, over the
oracles of `Common/RandomPermutation.lean` with bounds in `ℝ≥0∞`: here are the same experiments
there, each named with the suffix `Vcv`. `LeanVM/Protocol/ExperimentRpm.lean` proves the statement's
forms from them.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open Common
  (RandomPermutationOracles OracleQueryLog PermutationQuery PermutationEdges queryPermutation)
open scoped ENNReal

/-! ### The experiment -/

/-- An adversary in the random-permutation model, in VCVio: a computation with private coins and
oracle access to `π` and `π⁻¹` that outputs a statement and a proof. -/
abbrev RandomPermutationAdversaryVcv : Type :=
  OracleComp RandomPermutationOracles (ProgramAndInput × Proof)

/-- An outcome of the experiment, its transcript VCVio's log. -/
structure ExperimentOutcomeVcv where
  program : LeanIsaProgram
  input : PublicInput
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order. -/
  transcript : OracleQueryLog

/-- **The random-permutation experiment**, in VCVio: the adversary, its queries recorded
(`Common.loggedOracles`), then the verifier over `π` on its statement and proof, the whole game run
against the lazily sampled permutation (`Common.runWithRandomPermutation`). -/
noncomputable def knowledgeSoundnessExperimentVcv (adversary : RandomPermutationAdversaryVcv) :
    ProbComp ExperimentOutcomeVcv :=
  Common.runWithRandomPermutation do
    let (((program, input), proof), transcript) ← (simulateQ Common.loggedOracles adversary).run []
    let accepted ← leanVmVerifier queryPermutation program input proof
    return ⟨program, input, proof, accepted, transcript⟩

/-! ### The extractor -/

/-- The permutation queries of a transcript and their answers, oldest first: its coins left out. -/
def permutationQueriesVcv (transcript : OracleQueryLog) : List
    (PermutationQuery KeccakState × KeccakState) :=
  transcript.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr q, y⟩ => some (q, y)

/-- A straight-line extractor on VCVio's log. -/
abbrev StraightLineExtractorVcv : Type :=
  (program : LeanIsaProgram) → PublicInput → OracleQueryLog → Proof → Option (Execution program)

/-! ### Knowledge soundness -/

/-- The adversary breaks soundness for `extractor` (`BreaksKnowledgeSoundness`'s). -/
def BreaksKnowledgeSoundnessVcv (extractor : StraightLineExtractorVcv)
    (outcome : ExperimentOutcomeVcv) : Prop :=
  outcome.accepted ∧ ¬ ∃ execution : Execution outcome.program,
    extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
      ValidExecution outcome.program outcome.input execution

/-- The knowledge-soundness bound in `ℝ≥0∞` (`knowledgeSoundnessBound`'s). -/
noncomputable def knowledgeSoundnessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 + (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 255

/-- **Knowledge soundness in the random-permutation model**, in VCVio
(`KnowledgeSoundness`'s). -/
def KnowledgeSoundnessVcv (extractor : StraightLineExtractorVcv) : Prop :=
  ∀ (adversary : RandomPermutationAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← knowledgeSoundnessExperimentVcv adversary}[
        BreaksKnowledgeSoundnessVcv extractor outcome] ≤
      knowledgeSoundnessBoundVcv Q

/-! ### Completeness -/

/-- A completeness adversary in the random-permutation model, in VCVio. -/
abbrev CompletenessAdversaryVcv : Type := OracleComp RandomPermutationOracles CompletenessChoice

/-- **The completeness experiment**, in VCVio (`completenessExperiment`'s), run against the lazily
sampled permutation. -/
noncomputable def completenessExperimentVcv (adversary : CompletenessAdversaryVcv) :
    ProbComp (CompletenessChoice × Bool) :=
  Common.runWithRandomPermutation do
    let choice ← adversary
    let accepted ← proveAndVerify queryPermutation choice.program choice.input
      (Prover.prove queryPermutation choice.program choice.input choice.execution choice.ρ
        (2 ^ 25))
    return (choice, accepted)

/-- The completeness bound in `ℝ≥0∞` (`completenessBound`'s). -/
noncomputable def completenessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508

/-- **Completeness in the random-permutation model**, in VCVio (`Completeness`'s). -/
def CompletenessVcv : Prop :=
  ∀ (adversary : CompletenessAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← completenessExperimentVcv adversary}[outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv Q

end LeanVM

end
