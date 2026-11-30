/-
  Snark.Compiler.FiatShamir.Defs

  The proof side of the Fiat-Shamir transform (`Snark/Statement/Compiler/Snark.lean`): a
  statement's seeding as a seeding of the random-oracle theorem, the two-oracle experiment of an
  argument, and the contract a cut of an argument's program gives its straight-line extractor.
-/

module

public import Snark.Extraction.Committed
public import Snark.Statement.Compiler.Snark
public import Snark.FiatShamir.Compile.Rom.Bridge

/-!
# The Fiat-Shamir transform, proof side

* `Seeding.toSeed`: a statement's seeding as the random-oracle theorem's (`Rom.Seed`): one hash
  step, the IV's preimage, then the permutation of `seedInput`.
* `Argument.verifierCalls`, `Argument.romExperiment`: the argument's verifier with Keccak-256 and
  Keccak-f[1600] two calls (`KeccakCalls`), and its experiment with the two calls answered by
  independent lazily sampled random functions: the adversary, then the verifier, one cache.
* `CutContract`: what the proofs need of an argument and a cut of its programs for the cut's
  extractor (`cutExtractOn`) to be knowledge sound: the program is the cut then the final query it
  returns; a round-by-round specification of the program from no doom, its returns in doom good
  runs; and on a good run the extractor on the cut's data and the words committed up to the cut
  returns a witness.
* `fsRomError`: the knowledge-soundness error of the two-oracle model, `fsKnowledgeError` without
  the transfer's term.
-/

@[expose] public section

namespace LeanVM.Protocol.Compiler

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash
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

/-- **The contract of a cut**, for the argument `A`, the relation `Relation`, a round-by-round
error `ε` and a final query's error `δ`: the program is the cut, then the final query it returns,
then acceptance; a specification of the program from no doom, every group within `ε` after its
grind, doom not holding at the empty history, every accepting run with well-shaped words passing
through doom at a boundary, and a return in doom accepting only on a good run; and on a good run
whose prefix `l₁` the cut returns `r` along, `extract` on `r`'s data and the words committed in
`l₁` returns a witness. -/
structure CutContract (A : Argument) {W : A.Statement → Type}
    (Relation : (x : A.Statement) → W x → Prop) (ε δ : ℝ≥0∞) where
  /-- The cut's data. -/
  Data : Type
  /-- The cut. -/
  cut : A.Statement → VerifierProgram (Data × VerifierProgram Unit)
  /-- The extractor on the cut's data and the committed words. -/
  extract : (x : A.Statement) → Data → List (ℕ × ℕ × Word) → Option (W x)
  /-- The program is the cut, then the final query, then acceptance. -/
  program_eq : ∀ x, A.program x = (cut x).bind fun r ↦ r.2.bind fun _ ↦ .ret true
  /-- The cut leaves a final query. -/
  finalQuery : ∀ {x : A.Statement} {l : List Ev} {r : Data × VerifierProgram Unit},
    (cut x).after l = some (.ret r) → FinalQuery δ r.2
  /-- The good runs. -/
  Good : A.Statement → List Ev → Prop
  /-- The program's specification. -/
  spec : ∀ x, Spec (A.program x) (fun _ ↦ False) (fun b h ↦ b = false ∨ Good x h) ε 0 0
  /-- No doom at the empty history. -/
  spec_nil : ∀ x, ¬ (spec x).D [] []
  /-- An accepting run with well-shaped words passes through doom at a boundary. -/
  doomed : ∀ {x : A.Statement} {h : List Ev}, (A.program x).after h = some (.ret true) →
    (∀ ht w W, Ev.commit ht w W ∈ h → WellShaped w W) →
    ∃ h₀, h₀ <+: h ∧ Boundary h₀ ∧ (spec x).D [] h₀
  /-- On a good run the extractor returns a witness. -/
  extract_good : ∀ {x : A.Statement} {l₁ l₂ : List Ev} {r : Data × VerifierProgram Unit},
    (cut x).after l₁ = some (.ret r) → (r.2.bind fun _ ↦ .ret true).after l₂ = some (.ret true) →
    Good x (l₁ ++ l₂) → ∃ w, extract x r.1 (commits l₁) = some w ∧ Relation x w

/-- **The knowledge-soundness error of the two-oracle model**: `fsKnowledgeError` without the
transfer's term. -/
noncomputable def fsRomError (ε δ : ℝ≥0∞) (n Q : ℕ) : ℝ≥0∞ :=
  ((Q + fsVerifierCalls n : ℕ) : ℝ≥0∞) *
      (ε + ((5 * (Q + fsVerifierCalls n) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    δ + (fsVerifierCalls n : ℝ≥0∞) * ((n / 2 : ℕ) * (2 ^ 256 : ℝ≥0∞)⁻¹)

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

end LeanVM.Protocol.Compiler

end
