module

public import Statement.CostMachine
public import Common.RandomPermutation

/-!
# leanVM's experiments in VCVio

The statement's experiments (`Statement/LeanVm.lean`, `Statement/CostMachine.lean`) are over its
own model (`Rpm.RpmComp`, probabilities in `Rat`); the proofs work in VCVio's, over the oracles of
`Common/RandomPermutation.lean` with bounds in `ℝ≥0∞`. Here are the same experiments in VCVio, each
named with the suffix `Vcv`: knowledge soundness (`KnowledgeSoundnessVcv`), the adversary's queries
recorded by VCVio's log (`Common.loggedOracles`), the extractor reading that log
(`StraightLineExtractorVcv`, `extractorComputedByVcv`), and completeness (`CompletenessVcv`).
`LeanVM/Protocol/ExperimentRpm.lean` proves the statement's forms from them.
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

/-- **An outcome of the experiment**: the statement and proof the adversary outputs, the
verifier's verdict, and the adversary's transcript, VCVio's log. -/
structure ExperimentOutcomeVcv where
  /-- The adversary's program. -/
  program : LeanIsaProgram
  /-- Its public input. -/
  input : PublicInput
  /-- Its proof. -/
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order. -/
  transcript : OracleQueryLog

/-- **The random-permutation experiment**: the adversary, its queries recorded
(`Common.loggedOracles`), then the verifier over `π` (`Common.queryPermutation`) on its statement
and proof, the whole game run against the lazily sampled permutation from no edge
(`Common.runWithRandomPermutation`). -/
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

/-- **A straight-line extractor** on VCVio's log: from the statement, the adversary's transcript
and the proof, an execution of the program, or none. -/
abbrev StraightLineExtractorVcv : Type :=
  (program : LeanIsaProgram) → PublicInput → OracleQueryLog → Proof → Option (Execution program)

/-! ### Knowledge soundness -/

/-- **The adversary breaks soundness** for the extractor `extractor`: the verifier accepts its
statement and proof, and the execution `extractor` extracts from the transcript and the proof is
not a valid execution of the program on the public input (no execution, `none`, is a break). -/
def BreaksKnowledgeSoundnessVcv (extractor : StraightLineExtractorVcv)
    (outcome : ExperimentOutcomeVcv) : Prop :=
  outcome.accepted ∧ ¬ ∃ execution,
    extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
      ValidExecution outcome.program outcome.input execution

/-- **The knowledge-soundness bound** for `Q` queries to `π` and `π⁻¹`, in `ℝ≥0∞`
(`knowledgeSoundnessBound`'s). -/
noncomputable def knowledgeSoundnessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 + 5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256

/-- **Knowledge soundness in the random-permutation model**, in VCVio, for the extractor
`extractor`: an adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free) breaks
soundness with probability at most `knowledgeSoundnessBoundVcv Q`. -/
def KnowledgeSoundnessVcv (extractor : StraightLineExtractorVcv) : Prop :=
  ∀ (adversary : RandomPermutationAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← knowledgeSoundnessExperimentVcv adversary}[
        BreaksKnowledgeSoundnessVcv extractor outcome] ≤
      knowledgeSoundnessBoundVcv Q

/-! ### Completeness -/

/-- A completeness adversary in the random-permutation model, in VCVio. -/
abbrev CompletenessAdversaryVcv : Type := OracleComp RandomPermutationOracles CompletenessChoice

/-- **The completeness experiment in the random-permutation model**, in VCVio: the adversary's
choice, then the honest prover on it and the verifier's verdict on its proof (`proveAndVerify`), all
over the same `π`, the whole game run against the lazily sampled permutation. -/
noncomputable def completenessExperimentVcv (adversary : CompletenessAdversaryVcv) :
    ProbComp (CompletenessChoice × Bool) :=
  Common.runWithRandomPermutation do
    let choice ← adversary
    let accepted ← proveAndVerify queryPermutation choice.program choice.input
      (Prover.prove queryPermutation choice.program choice.input choice.execution choice.ρ
        (2 ^ 35))
    return (choice, accepted)

/-- **The completeness bound** for `Q` queries to `π` and `π⁻¹`, in `ℝ≥0∞`
(`completenessBound`'s). -/
noncomputable def completenessBoundVcv (Q : ℕ) : ℝ≥0∞ :=
  (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508

/-- **Completeness in the random-permutation model**, in VCVio: an adversary of at most `Q` queries
to `π` and `π⁻¹` (its coins free) chooses a program, a public input, an execution and a rate; the
choice is in scope and yet the honest prover's proof is rejected, or none is made, with probability
at most `completenessBoundVcv Q`. -/
def CompletenessVcv : Prop :=
  ∀ (adversary : CompletenessAdversaryVcv) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← completenessExperimentVcv adversary}[outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv Q

/-! ### The extractor a program computes, on VCVio's log -/

namespace CostMachine

instance {S : Type} [Encode S] : Encode (PermutationQuery S) :=
  .via fun | .forward x => (0, x) | .inverse y => (1, y)

/-- **The extractor's input** from VCVio's log: the program, the public input, the transcript's
permutation queries, the proof. -/
def encodeLeanVmKnowledgeExtractorInputVcv (program : Semantics.LeanIsaProgram)
    (input : PublicInput) (transcript : OracleQueryLog) (proof : Proof) : List ℕ :=
  encode program ++ encode input ++ encode (permutationQueriesVcv transcript) ++ encode proof

end CostMachine

/-- **The extractor a program computes**, on VCVio's log (`extractorComputedBy`'s). -/
def extractorComputedByVcv (knowledgeExtractorProgram : CostMachine.Program) :
    StraightLineExtractorVcv :=
  fun program input transcript proof ↦
    (CostMachine.outputWithin knowledgeExtractorProgram leanVmKnowledgeExtractorSizeBound
        (CostMachine.leanVmKnowledgeExtractorBudget (CostMachine.announcedStackLog program proof)
          (permutationQueriesVcv transcript).length)
        (CostMachine.encodeLeanVmKnowledgeExtractorInputVcv program input transcript proof)).bind
          (CostMachine.decodeExecution program)

end LeanVM

end
