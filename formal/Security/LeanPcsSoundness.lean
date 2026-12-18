module

public import Spec.Schemes.LeanPcsVerifier
public import Security.Probability

/-!
# leanPCS: extraction

The end statement on leanPCS's verifier (`Spec/Schemes/LeanPcsVerifier.lean`) in the
random-permutation model (`Probability.lean`), `LeanPcs.Extraction`. It depends on no honest
prover: completeness is `LeanPcsCompleteness.lean`.

The rate exponent is fixed before the game, as the claim's bytes do not hold it (`verifyBytesWith`).
An adversary commits, then opens its commitment at a point it chooses afterwards. A straight-line
extractor reads the commitment and the queries the adversary asked before committing, and outputs
words. Except with the bound's probability, every opening the verifier accepts is a claim that holds
of these words. The words are fixed before the point is chosen, so the statement says the
commitment binds a polynomial; a claim alone, with no such order, holds of some words whatever its
point and value.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **A claim holds of the words** if the multilinear extension of the words at the point is the
value, the word of index `t` at the bits of `t`, bit `0` first. -/
def PcsClaim.Holds {n : Nat} (claim : PcsClaim n) (words : Vector K (2 ^ n)) : Prop :=
  multilinearEval (words.toList.map ofK) claim.point.toList = claim.value

/-- **An adversary's commitment**: the number of variables `n` and a commitment, and its opening
phase, a computation of the model that outputs a claim on the commitment and a proof. -/
structure CommitmentAndOpening where
  n : Nat
  commitment : Commitment
  opening : Rpm.Comp (PcsClaim n × Proof)

/-- **An adversary against extraction**: a computation of the model (coins, `π` and `π⁻¹`) that
commits, its output the commitment and the opening phase. -/
abbrev ExtractionAdversary : Type := Rpm.Comp CommitmentAndOpening

/-- **An extraction adversary makes at most `Q` calls of `π` and `π⁻¹` on every path**, before and
after it commits together (`Rpm.Free.QueryCostWithin`). -/
def ExtractionAdversary.CallsAtMost (adversary : ExtractionAdversary) (Q : Nat) : Prop :=
  adversary.QueryCostWithin Rpm.permutationCallCost Q fun output rest ↦
    output.opening.QueryCostAtMost Rpm.permutationCallCost rest

/-- **What the extraction experiment outputs**: the shape, the commitment, the queries asked before
committing, the claim, the proof and the verdict. -/
structure ExtractionOutcome where
  shape : Shape
  commitment : Commitment
  /-- The queries the adversary asked before it committed, and their answers (`Rpm.Log`). -/
  commitLog : Rpm.Log
  claim : PcsClaim shape.n
  proof : Proof
  /-- The verifier accepted the opening. -/
  accepted : Bool

/-- **The extraction experiment** at the rate exponent `logInvRate`: the adversary until it commits,
each of its queries recorded (`Rpm.recordQuery`) from an empty log; then its opening phase; then
the verifier over `π` (`Rpm.queryPermutation`) on the opening, at the shape of the adversary's `n`
and `logInvRate`. -/
def extractionExperiment (logInvRate : Nat) (adversary : ExtractionAdversary) :
    Rpm.Comp ExtractionOutcome := do
  let (output, commitLog) ← (adversary.interp Rpm.recordQuery).run []
  let (claim, proof) ← output.opening
  let shape : Shape := ⟨output.n, logInvRate⟩
  let accepted ← verifyWith Rpm.queryPermutation shape output.commitment claim proof
  return ⟨shape, output.commitment, commitLog, claim, proof, accepted⟩

/-- **A straight-line extractor**: from a shape, a commitment and the queries asked before it was
output (`Rpm.Log`), the `2^n` committed words, or none. It reads neither the claim nor the proof,
and neither queries `π` nor runs the adversary again. -/
abbrev CommitmentExtractor : Type :=
  (shape : Shape) → Commitment → Rpm.Log → Option (Vector K (2 ^ shape.n))

/-- **The adversary breaks extraction**: the verifier accepts its opening, and the claim does not
hold of the words the extractor extracts from the commitment and the commit log (no words, `none`,
is a break). -/
def BreaksExtraction (extractor : CommitmentExtractor) (outcome : ExtractionOutcome) : Prop :=
  outcome.accepted ∧ ¬ ∃ words, extractor outcome.shape outcome.commitment outcome.commitLog =
    some words ∧ outcome.claim.Holds words

/-- **The extraction bound** for `Q` calls of `π` and `π⁻¹`: `2^-160` for each call of the adversary
and each of the at most `2^15` of the verifier, and a quadratic term:
`(Q + 2^15) / 2^160 + (Q + 2^15)² / 2^319`. -/
def extractionBound (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 15) / 2 ^ 160 + ((Q : Rat) + 2 ^ 15) ^ 2 / 2 ^ 319

/-- **Extraction in the random-permutation model**, for the extractor `extractor`: at every rate
exponent, an adversary of at most `Q` calls of `π` and `π⁻¹` on every path
(`ExtractionAdversary.CallsAtMost`, its coins free) breaks extraction, against the lazily sampled
permutation, with probability at most `extractionBound Q`. -/
def Extraction (extractor : CommitmentExtractor) : Prop :=
  ∀ (logInvRate : Nat) (adversary : ExtractionAdversary) (Q : Nat), adversary.CallsAtMost Q →
    Rpm.Pr (Rpm.run (extractionExperiment logInvRate adversary)) (BreaksExtraction extractor) ≤
      extractionBound Q

end LeanPcs

end
