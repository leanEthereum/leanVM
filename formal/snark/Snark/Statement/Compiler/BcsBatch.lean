/-
  Snark.Statement.Compiler.BcsBatch

  Batch knowledge soundness of a Fiat-Shamir argument in the random-permutation model: an
  adversary outputs a list of statements and proofs against one permutation and pays for their
  verification; for the BCS transformation and the SNARK of a polynomial IOP, the bound is the
  single proof's at the total count of permutation calls.
-/

module

public import Snark.Statement.Compiler.Bcs
public import Snark.Statement.Compiler.SnarkIop

/-!
# Batch knowledge soundness

**The batch adversary** (`BatchAdversary`) outputs a list of statements and proofs. It pays for their verification: what it runs (`Argument.batchRun`) is its computation, then the verifier on every pair it output, over the same permutation, so the verifiers' permutation calls are among its queries and in its transcript.

**The batch experiment** (`Argument.batchKnowledgeExperiment`) runs that computation against one lazily sampled permutation, its queries recorded, and returns per pair the statement, the proof, the verdict and the transcript. **Batch knowledge soundness** (`Argument.BatchKnowledgeSound`): for a straight-line extractor, with the same extractor per pair reading the transcript, a computation of at most `Q` permutation calls (its own and the verifiers' together) outputs some accepted pair whose extraction returns no witness with probability at most `bound Q`.

The bound does not depend on the number `k` of pairs: the verifiers' calls are inside `Q`. An adversary of `Q₀` calls of its own with at most `k` pairs runs at most `Q₀ + k·V·2^30` calls with the verifications (`V = fsVerifierCalls n`; every verifier query a hash of at most `2^30` permutation calls), the count the bound is taken at.

* `BcsBatchKnowledgeSound`: under `BcsKnowledgeSound`'s hypotheses, the BCS transformation is batch knowledge sound for the paper's extractor with the bound `fsKnowledgeError εmax δ n`.
* `SnarkArgumentBatchKnowledgeSound`: under `SnarkArgumentKnowledgeSound`'s hypotheses, the SNARK's argument is batch knowledge sound for the extractor of its cut with the bound `fsKnowledgeError ε δ n`.
-/

@[expose] public section

namespace Snark

open LeanVM.Parameters Iop
open OracleComp OracleSpec
open Common (RandomPermutationOracles queryPermutation)

/-- **A batch adversary**: a computation with private coins and access to `π` and `π⁻¹` that
outputs a list of statements and proofs. -/
abbrev BatchAdversary (X : Type) : Type := OracleComp RandomPermutationOracles (List (X × Proof))

namespace Argument

variable (A : Argument)

/-- **The batch adversary paying for verification**: its computation, then the verifier over `π`
on every pair it output, in order; each pair with its verdict. -/
def batchRun (adversary : BatchAdversary A.Statement) :
    OracleComp RandomPermutationOracles (List ((A.Statement × Proof) × Bool)) := do
  let pairs ← adversary
  pairs.mapM fun z ↦ (z, ·) <$> A.verifier queryPermutation z.1 z.2

/-- **The batch experiment**: the batch adversary and its verifications, their queries recorded,
against the lazily sampled permutation from no edge; per pair, the statement, the proof, the
verdict and the transcript. -/
noncomputable def batchKnowledgeExperiment (adversary : BatchAdversary A.Statement) :
    ProbComp (List (Outcome A.Statement)) :=
  Common.runWithRandomPermutation do
    let (results, transcript) ← (simulateQ Common.loggedOracles (A.batchRun adversary)).run []
    return results.map fun r ↦ ⟨r.1.1, r.1.2, r.2, transcript⟩

/-- **Batch knowledge soundness**, for the extractor `extractor` and the relation `Relation`: a
batch adversary whose run with the verifications makes at most `Q` calls of `π` and `π⁻¹` (its
coins free) outputs some pair the verifier accepts while the extractor on the transcript returns no
witness of the relation with probability at most `bound Q`. -/
def BatchKnowledgeSound {W : A.Statement → Type} (Relation : (x : A.Statement) → W x → Prop)
    (extractor : StraightLineExtractor A.Statement W) (bound : ℕ → ENNReal) : Prop :=
  ∀ (adversary : BatchAdversary A.Statement) (Q : ℕ),
    Common.QueryCostAtMost (A.batchRun adversary) Common.permutationCallCost Q →
    Pr{let os ← A.batchKnowledgeExperiment adversary}[
        ∃ o ∈ os, o.accepted ∧ ¬ ∃ w, extractor o.statement o.transcript o.proof = some w ∧
          Relation o.statement w] ≤
      bound Q

end Argument

/-- **The BCS transformation is batch knowledge sound** for the paper's extractor, at the single
proof's bound: see the module docstring. -/
def BcsBatchKnowledgeSound : Prop :=
  ∀ {X : Type} {W : X → Type} (I : Iop X W) (σ : Seeding X) (K : I.FinalCut)
    (ε : X → List Ev → ENNReal) (εmax δ : ENNReal) (E : (x : X) → List Ev → Option (W x))
    (height n : ℕ),
    σ.Valid → I.KnowledgeSound ε E → (∀ x l, ε x l ≤ εmax) → K.Sound δ E →
    (∀ x, Resources (I.verifier x) height n 64) →
    (I.argument σ).BatchKnowledgeSound I.rel (bcsExtractor I σ K E) (fsKnowledgeError εmax δ n)

/-- **The SNARK's argument is batch knowledge sound** for an extractor of its cut that returns a
witness where the scheme's extractor does, at the single proof's bound: see the module
docstring. -/
def SnarkArgumentBatchKnowledgeSound : Prop :=
  ∀ (S : SnarkPiop) (C : PolyCommitment) (dec : ListDecoder) {D : Type}
    (cut : S.Statement → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : S.Statement) → D → List (ℕ × ℕ × Word) → Option (S.Witness x))
    (ε δ : ENNReal) (height n : ℕ),
    C.WhirReady dec → C.err ≤ ε → S.Sound C ε → (∀ x, ReadsOnly (S.announce x)) →
    S.seeding.Valid → (∀ x, Resources (S.program C x) height n 64) →
    (∀ x, S.program C x = (cut x).bind fun r ↦ r.2.bind fun _ ↦ .ret true) →
    (∀ {x : S.Statement} {l : List Ev} {r : D × VerifierProgram Unit},
      (cut x).after l = some (.ret r) → FinalQuery δ r.2) →
    (∀ {x : S.Statement} {l₁ l₂ : List Ev} {r : D × VerifierProgram Unit},
      (cut x).after l₁ = some (.ret r) → (r.2.bind fun _ ↦ .ret true).after l₂ = some (.ret true) →
      S.SchemeWitness C x (l₁ ++ l₂) → ∃ w, extract x r.1 (commits l₁) = some w ∧ S.Relation x w) →
    (S.argument C).BatchKnowledgeSound S.Relation (cutExtractor S.seeding cut extract)
      (fsKnowledgeError ε δ n)

end Snark

end
