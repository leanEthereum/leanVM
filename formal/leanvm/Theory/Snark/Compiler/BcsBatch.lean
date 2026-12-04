/-
  Snark.Statement.Compiler.BcsBatch

  Batch knowledge soundness of a Fiat-Shamir argument in the random-permutation model: an
  adversary outputs a list of statements and proofs against one permutation and pays for their
  verification.
-/

module

public import Snark.Statement.Compiler.Snark

/-!
# Batch knowledge soundness

**The batch adversary** (`BatchAdversary`) outputs a list of statements and proofs. It pays for their verification: what it runs (`Argument.batchRun`) is its computation, then the verifier on every pair it output, over the same permutation, so the verifiers' permutation calls are among its queries and in its transcript.

**The batch experiment** (`Argument.batchKnowledgeExperiment`) runs that computation against one lazily sampled permutation, its queries recorded, and returns per pair the statement, the proof, the verdict and the transcript. **Batch knowledge soundness** (`Argument.BatchKnowledgeSound`): for a straight-line extractor, with the same extractor per pair reading the transcript, a computation of at most `Q` permutation calls (its own and the verifiers' together) outputs some accepted pair whose extraction returns no witness with probability at most `bound Q`.

The bound does not depend on the number `k` of pairs: the verifiers' calls are inside `Q`. Batch knowledge soundness follows from knowledge soundness at the same bound (`Snark.Argument.batchKnowledgeSound_of_knowledgeSound`).
-/

@[expose] public section

namespace Snark

open Common.Parameters Iop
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

end Snark

end
