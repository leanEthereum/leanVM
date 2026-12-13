/-
  Snark.Compiler.Bcs.Defs

  The proof side of the Fiat-Shamir transform (`Security/Snark.lean`): a
  statement's seeding as a seeding of the random-oracle theorem, the two-oracle experiment of an
  argument, and the contract a cut of an argument's program gives its straight-line extractor.
-/

module

public import Snark.Extraction.Committed
public import Security.Snark
public import Theory.Snark.Compiler.Snark
public import Snark.Rom.Bridge

/-!
# The Fiat-Shamir transform, proof side

* `Seeding.toSeed`: a statement's seeding as the random-oracle theorem's (`Rom.Seed`): one hash
  step, the IV's preimage, then the permutation of `seedInput`.
* `Argument.verifierCalls`, `Argument.romExperiment`: the argument's verifier with Keccak-256 and
  Keccak-f[1600] two calls (`KeccakCalls`), and its experiment with the two calls answered by
  independent lazily sampled random functions: the adversary, then the verifier, one cache.
* `fsRomError`: the knowledge-soundness error of the two-oracle model, `fsKnowledgeError` without
  the transfer's term.
-/

@[expose] public section

namespace Snark

open Common.Parameters Common Common.Transcript Iop Common.Parameters
open Common.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-- **The seeding of `x` as a seeding of the random-oracle theorem**: one hash step, the IV's
preimage, then the permutation of the IV and the public digest. -/
def Seeding.toSeed {X : Type} (σ : Seeding X) (x : X) : Rom.Seed where
  hs := [fun _ ↦ σ.ivPreimage x]
  fin ds := seedInput (ds.getD 0 default) (σ.publicDigest x)

namespace Argument

variable (A : Argument)

/-- **The verifier with the two calls**: the seed, then the program on the proof, every hash a
call of Keccak-256 and every permutation a call of Keccak-f[1600]. -/
def verifierCalls (z : A.Statement × Proof) : OracleComp KeccakCalls Bool :=
  Rom.verifierComp (A.seeding.toSeed z.1) (A.program z.1) z.2

/-- **The two-oracle experiment**: the adversary from the empty cache, then the verifier on its
statement and proof from the cache the adversary left; the statement and proof, the verdict, the
final cache and the adversary's cache. -/
noncomputable def romExperiment (B : OracleComp KeccakCalls (A.Statement × Proof)) :
    ProbComp (((A.Statement × Proof) × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) :=
  do
  let (z, adversaryCache) ← (simulateQ KeccakCalls.randomOracle B).run ∅
  let (verdict, cache) ← (simulateQ KeccakCalls.randomOracle (A.verifierCalls z)).run adversaryCache
  return ((z, verdict), cache, adversaryCache)

end Argument

/-- **The knowledge-soundness error of the two-oracle model**: `fsKnowledgeError` without the
transfer's term. -/
noncomputable def fsRomError (ε δ : ℝ≥0∞) (n Q : ℕ) : ℝ≥0∞ :=
  ((Q + fsVerifierCalls n : ℕ) : ℝ≥0∞) *
      (ε + ((5 * (Q + fsVerifierCalls n) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    δ + (fsVerifierCalls n : ℝ≥0∞) * ((n / 2 : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹)

/-- The two-oracle error without the cut's availability, then the availability. -/
theorem fsRomError_zero_add (ε δ : ℝ≥0∞) (n Q : ℕ) :
    fsRomError ε 0 n Q + δ = fsRomError ε δ n Q := by
  simp only [fsRomError, add_zero]
  exact add_right_comm _ _ _

theorem fsKnowledgeError_eq (ε δ : ℝ≥0∞) (n Q : ℕ) :
    fsKnowledgeError ε δ n Q =
      fsRomError ε δ n Q + ((Q + fsVerifierCalls n * 2 ^ 30 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 508 := rfl

/-- The extractor of a cut on a two-oracle cache: the cache's hash and permutation answers, its
answered messages the keys. -/
noncomputable def cutExtractRom {X : Type} {W : X → Type} {D : Type} (σ : Seeding X)
    (cut : X → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : X) → D → List (ℕ × ℕ × Word) → Option (W x)) (x : X)
    (c : KeccakCalls.QueryCache) (proof : Proof) : Option (W x) :=
  cutExtractOn σ cut extract x (fun b ↦ c (.inl b))
    (Extraction.supportKeys fun b ↦ c (.inl b)) (fun t ↦ c (.inr t)) proof

end Snark

end
