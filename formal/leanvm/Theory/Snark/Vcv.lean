module

public import Security.Snark
public import Common.RandomPermutation
public import VCVio.EvalDist.ProbabilityNotation

/-!
# The SNARK notion in VCVio

The SNARK notion (`Security/Snark.lean`) is over the statement's own model (`Rpm.Comp`,
probabilities in `Rat`). The component statements work in VCVio's, over the oracles of
`Common.RandomPermutation` with bounds in `ℝ≥0∞`: here are the same adversaries, experiments and
knowledge soundness there, each named with the suffix `Vcv`, and the statement's straight-line
extractor read on VCVio's log (`StraightLineExtractor.toVcv`). The proofs bridge the two
(`Rpm.Pr_run`, `Common.Probability`).
-/

@[expose] public section

namespace Snark

open Common.Parameters Common Iop
open Iop.Prover (Script)
open OracleComp OracleSpec
open Common (RandomPermutationOracles OracleQueryLog PermutationQuery queryPermutation)

/-! ## Knowledge soundness -/

/-- An adversary in VCVio: a computation with private coins and access to `π` and `π⁻¹` that
outputs a statement and a proof. -/
abbrev AdversaryVcv (X : Type) : Type := OracleComp RandomPermutationOracles (X × Proof)

/-- An outcome of the experiment in VCVio: the statement and proof, the verdict, and the
adversary's transcript, VCVio's log. -/
structure OutcomeVcv (X : Type) where
  /-- The adversary's statement. -/
  statement : X
  /-- Its proof. -/
  proof : Proof
  /-- The verifier accepted the proof. -/
  accepted : Bool
  /-- The adversary's queries and their answers, in order. -/
  transcript : OracleQueryLog

/-- **A straight-line extractor on VCVio's log**: from the statement, the adversary's transcript
and the proof, a witness, or none. -/
abbrev StraightLineExtractorVcv (X : Type) (W : X → Type) : Type :=
  (x : X) → OracleQueryLog → Proof → Option (W x)

/-- **An extractor returns only witnesses** (`ReturnsValidWitnesses`'s, on VCVio's log). -/
def ReturnsValidWitnessesVcv {X : Type} {W : X → Type} (Relation : (x : X) → W x → Prop)
    (extractor : StraightLineExtractorVcv X W) : Prop :=
  ∀ x transcript proof w, extractor x transcript proof = some w → Relation x w

/-- **VCVio's log as the statement's** (`Rpm.Log`): a coin of `n` with its value, a call `π x` or
`π⁻¹ y` with its answer, in order. -/
def logOfVcv (transcript : OracleQueryLog) : Rpm.Log :=
  transcript.map fun
    | ⟨.inl n, u⟩ => ⟨.coin n, u⟩
    | ⟨.inr (.forward x), y⟩ => ⟨.permutation (.forward x), y⟩
    | ⟨.inr (.inverse y), x⟩ => ⟨.permutation (.inverse y), x⟩

/-- **The statement's extractor on VCVio's log**: it reads the log as the statement's
(`logOfVcv`). -/
def StraightLineExtractor.toVcv {X : Type} {W : X → Type} (extractor : StraightLineExtractor X W) :
    StraightLineExtractorVcv X W :=
  fun x transcript proof ↦ extractor x (logOfVcv transcript) proof

/-- **The experiment** in VCVio (`Argument.knowledgeExperiment`'s): the adversary, its queries
recorded (`Common.loggedOracles`), then the verifier over `π` on its statement and proof, against
the lazily sampled permutation from no edge (`Common.runWithRandomPermutation`). -/
noncomputable def Argument.knowledgeExperimentVcv (A : Argument)
    (adversary : AdversaryVcv A.Statement) : ProbComp (OutcomeVcv A.Statement) :=
  Common.runWithRandomPermutation do
    let ((x, proof), transcript) ← (simulateQ Common.loggedOracles adversary).run []
    let accepted ← A.verifier queryPermutation x proof
    return ⟨x, proof, accepted, transcript⟩

/-- **Knowledge soundness** in VCVio (`Argument.KnowledgeSound`'s), for the extractor `extractor`
and the relation `Relation`: an adversary of at most `Q` queries to `π` and `π⁻¹` (its coins free)
makes the verifier accept while the extractor returns no witness of the relation with probability
at most `bound Q`. -/
def Argument.KnowledgeSoundVcv (A : Argument) {W : A.Statement → Type}
    (Relation : (x : A.Statement) → W x → Prop) (extractor : StraightLineExtractorVcv A.Statement W)
    (bound : ℕ → ENNReal) : Prop :=
  ∀ (adversary : AdversaryVcv A.Statement) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let o ← A.knowledgeExperimentVcv adversary}[
        o.accepted ∧ ¬ ∃ w, extractor o.statement o.transcript o.proof = some w ∧
          Relation o.statement w] ≤
      bound Q

/-! ## Completeness -/

/-- **The completeness experiment** in VCVio (`Argument.completenessExperiment`'s): the script's
compiled proof, `fuel` nonces per proof of work, then the verifier's verdict on it, both over `π`,
against the lazily sampled permutation; no proof is a failure. -/
noncomputable def Argument.completenessExperimentVcv (A : Argument) (script : Script Unit)
    (x : A.Statement) (fuel : ℕ) : ProbComp Bool :=
  Common.runWithRandomPermutation do
    match ← A.prover queryPermutation script x fuel with
    | none => pure false
    | some proof => A.verifier queryPermutation x proof

/-! ## The transcript's permutation queries -/

/-- The permutation queries of VCVio's log and their answers, oldest first: its coins left out
(`permutationQueries`'s). -/
def permutationQueriesVcv (transcript : OracleQueryLog) : List
    (PermutationQuery KeccakState × KeccakState) :=
  transcript.filterMap fun
    | ⟨.inl _, _⟩ => none
    | ⟨.inr q, y⟩ => some (q, y)

end Snark

end
