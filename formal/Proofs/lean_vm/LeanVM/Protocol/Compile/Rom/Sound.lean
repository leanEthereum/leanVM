/-
  LeanVM.Protocol.Compile.Rom.Sound

  The random-oracle theorem of the compiled verifier: Fiat-Shamir over a duplex sponge with proof
  of work and Merkle commitments (BCS) turns a doom certificate of a verifier program into a bound
  on the probability that the compiled verifier, run with Keccak-256 and Keccak-f[1600] modelled
  as independent random oracles, accepts a proof whose extracted history passes through doom.
-/

module

import LeanVM.Protocol.Compile.Rom.SoundG
public import LeanVM.Protocol.Compile.Rom.Bridge
public import LeanVM.Protocol.WithHash
public import LeanVM.Protocol.Compile.Rom.Potential

/-!
# The random-oracle theorem of the compiled verifier

Let `P : VerifierProgram Bool` be a verifier program (`LeanVM.Protocol.Compile.VerifierProgram`)
with a doom certificate `C : Cert P`, and `σ : Seeds X` a family of seedings of the Fiat-Shamir
sponge, one per statement `x : X`, each with the root history `σ.root x` at which its seed puts `P`.
The verifier of a statement and a proof (`verifierFam σ P`, `LeanVM.Protocol.Compile.Rom.Bridge`)
seeds the sponge by `σ.seed x`, then runs `P` from its root node on the proof, every hash a query
to a random oracle `Bytes →ₒ Digest256` and every permutation of the sponge a query to an
independent random oracle `KState →ₒ KState` (`HashSpec`).

In the experiment `romExperiment A (verifierFam σ P)` the adversary `A`, an oracle computation
with at most `Q_A` queries to the two oracles together, outputs a statement `x` and a proof `π`;
the verifier, with at most `Q_V` queries on every statement and proof, runs on them against the
same lazily sampled random oracles. `romSound` bounds the probability that the verifier accepts
while some boundary prefix of the *extracted history*, past the root, is doomed:

  `Pr[accept ∧ ∃ h₀, root x ≤ h₀ ≤ extracted history, Boundary h₀ ∧ C.D h₀]`
  `  ≤ (Q_A + Q_V) · εmax + failBound σ.refsOf (Q_A + Q_V)`,

where

* `εmax` bounds `2^-min(grindBits h, 64) · C.ε h` for every history `h`: the certificate's
  escape bound of each group of challenges, discounted by the proof of work before it;
* `failBound σ.refsOf N = (4 + |σ.offs|) N (N + 1) / 2^257`, the sum over `k < N` of
  `failStep σ k = (4 + |σ.offs|)(k + 1) / 2^256` (`Seeds.refsOf`), the probability that a fresh answer at a log of
  `k` entries collides with or predicts a value the log refers to (`Fail`): a hash answer that is an
  earlier hash output, a Merkle child or seeding digest inside an earlier input, a root absorbed
  by a permutation input of nonzero capacity, or the IV one of zero capacity carries (at most four
  values per permutation input); a permutation answer whose
  capacity (`576` bits) is an earlier output's or input's, or zero;
* the extracted history (`extractedFrom`) is the interactive history of the verifier's run on
  `π` from the root, every query answered by the final random-oracle cache, every commitment
  holding the word extracted for its root from the hash answers of that cache (`extract`), `[]`
  if the run does not reach a verdict. Its doomed boundary prefixes are what the knowledge
  extractor reads off: a proof accepted with no doomed boundary prefix is one from whose
  extracted words a witness is read.

## The proof

A potential on the oracles' ordered log (`pot`, `LeanVM.Protocol.Compile.Rom.Potential`): `1`
once some answer collided with or predicted a referenced value (`Fail`), otherwise the sum, over
the groups of challenges the log has started from doomed boundaries, of their escape
probabilities conditioned on the challenges drawn so far, capped at `1`. It vanishes on the empty
log (`pot_nil`), rises by at most `εmax + failStep σ |ℓ|` in expectation at each fresh query to
either oracle (`step_ineqH`, `step_ineqF`), and is `1` on every reachable final
log on which the verifier accepts with a doomed boundary prefix (`final_ineqGen`). The engine
(`LeanVM.Protocol.ToVCVio.Rom`) sums these increments over the log's lengths `0` to
`Q_A + Q_V - 1` into the bound. When `εmax ≥ 1` the bound exceeds one (the verifier queries at
least once). The proof is that of the general form, `romSound_logGen`
(`LeanVM.Protocol.Compile.Rom.SoundG`), of which the theorems here are the case of a stock family
of seedings, the stock completion and nothing programmed.

## Decisions

* The proof-of-work factor is `2^-min(b, 64)`: the predicate `powOk` tests the fourth lane of the
  permutation that absorbs the nonce, so for `b > 64` it holds with probability `2^-64`, not
  `2^-b`. leanVM grinds `queryGrindingBits = 17` bits. That permutation's first four lanes give the
  group's first challenge (`ground`), uniform given the fourth lane (`powEquiv`), and its later
  challenges come from later permutations, whose inputs carry the permutation's capacity, so the
  proof of work's factor and the group's escape probability multiply.
* Keccak-f[1600] is modelled as a random function on states, not a random permutation.
* Each seeding is hash steps then one permutation (`Seed`): leanVM's
  `F(IV ‖ pi ‖ 0)` with `IV = H(tag ‖ bytecode)` is one hash step and the permutation.
* The statement is the adversary's: one program `P` with one certificate covers every statement
  by its root history, and the family's seeds are told apart by their permutation inputs
  (`Seeds.inj`). A fixed statement is a family of one.
* The bad event reads the final random-oracle cache only (`extractedFrom` of `z.2`), so it is a
  statement about VCVio's `randomOracle`; the order of the log is used only in the proof.
-/

namespace LeanVM.Protocol.Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

@[expose] public section

/- The enumerations of the digests and of `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- For seedings with no offsets, as leanVM's and the batching's, the failure term is
`N (N + 1) / 2^255`. -/
theorem failBound_of_offs_nil {X : Type} {σ : Seeds X} (h : σ.offs = []) (N : ℕ) :
    failBound σ.refsOf N = ((N * (N + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 := by
  show (((4 + σ.offs.length) * (N * (N + 1)) : ℕ) : ℝ≥0∞) / 2 ^ 257 = _
  rw [h, List.length_nil, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat,
    show (2 : ℝ≥0∞) ^ 257 = 4 * 2 ^ 255 by
      rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← pow_add],
    ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- Some boundary prefix, past the statement's root, of the extracted history of the verifier's
run on the statement and proof `z`, under the answers of the cache `c`, is doomed. -/
def Doomed {X : Type} {P : VerifierProgram Bool} {G : List Ev → Prop} (C : CertG P G) (σ : Seeds X) (z : X × Proof)
    (c : KeccakCalls.QueryCache) : Prop :=
  ∃ h₀, h₀ <+: extractedFrom (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (σ.seed z.1)
      (nodeAt P (σ.root z.1)) (σ.root z.1) z.2 ∧
    (σ.root z.1).length ≤ h₀.length ∧ Boundary h₀ ∧ C.D h₀

/-- **The random-oracle theorem for an event of the log**: for a certificate `C : CertG P G`,
whose doom may accept where the history satisfies `G`, the probability that the verifier accepts
while `bad` holds is at most `(QA + QV) · εmax + failBound σ.refsOf (QA + QV)`, if `bad`, on accepted
proofs without failure, gives a doomed boundary prefix of the extracted history and the extracted
history failing `G`. -/
theorem romSound_logG {X : Type} (P : VerifierProgram Bool) {G : List Ev → Prop} (C : CertG P G)
    (σ : Seeds X) (hroot : ∀ x, RootOk P (σ.root x)) (hfit : RowsFit P) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (QV : ℕ) (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV)
    (bad : X × Proof → Log 4 → Prop)
    (hbad : ∀ z ℓ, ¬ Fail σ.refsOf ℓ →
      verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true →
        bad z ℓ → Doomed C σ z (cacheOf ℓ) ∧
          ¬ G (extractedFrom (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1))
            (σ.root z.1) z.2)) :
    Pr{let z ← logExperiment A (verifierFam σ P)}[z.1.2 = true ∧ bad z.1.1 z.2] ≤
      (QA + QV : ℕ) * εmax + failBound σ.refsOf (QA + QV) := by
  have hv : ∀ z ℓ, simulateQ (lookImpl ℓ) (verifierFam σ P z) = some true →
      verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true :=
    fun z ℓ h ↦ by
      rw [verifierFam, simulateQ_verify] at h
      exact h
  have h := romSound_logGen P C σ.gen Completion.stock (Completion.fits_stock P)
    (rootOkGen_gen hroot) hfit εmax hε (fun _ ↦ default) A QA hA (verifierFam σ P) QV hV
    (fun z ℓ _ _ hs ↦ by
      obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify_from (σ.root z.1) (hv z ℓ hs)
      obtain ⟨c, hc⟩ := (xrun_iff_xrunC _ _ _ _ _ _ _).mp ⟨s, hx⟩
      rw [hashAt_keccak]
      exact ⟨seed, c, _, hseed, hc⟩)
    bad
    (fun z ℓ hf _ hs hb ↦ by
      obtain ⟨⟨h₀, h1, h2, h3, h4⟩, hG⟩ := hbad z ℓ hf (hv z ℓ hs) hb
      rw [hashAt_keccak]
      refine ⟨⟨h₀, ?_, h2, h3, h4⟩, ?_⟩
      · rw [extractedGen_stock]
        exact h1
      · rw [extractedGen_stock]
        exact hG)
  have e : logExperimentProg σ.gen.prog (fun _ ↦ default) A (verifierFam σ P) =
      logExperiment A (verifierFam σ P) := logExperimentProg_false _ A _
  rw [e] at h
  exact h

/-- **The random-oracle theorem for an event of the log that implies doom** on accepted proofs
without failure: `romSound_logG` with no acceptance predicate. -/
theorem romSound_log {X : Type} (P : VerifierProgram Bool) (C : Cert P) (σ : Seeds X)
    (hroot : ∀ x, RootOk P (σ.root x)) (hfit : RowsFit P) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (QV : ℕ) (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV)
    (bad : X × Proof → Log 4 → Prop)
    (hbad : ∀ z ℓ, ¬ Fail σ.refsOf ℓ →
      verify (lookH ℓ) (lookF ℓ) (σ.seed z.1) (nodeAt P (σ.root z.1)) z.2 = some true →
        bad z ℓ → Doomed C σ z (cacheOf ℓ)) :
    Pr{let z ← logExperiment A (verifierFam σ P)}[z.1.2 = true ∧ bad z.1.1 z.2] ≤
      (QA + QV : ℕ) * εmax + failBound σ.refsOf (QA + QV) :=
  romSound_logG P C σ hroot hfit εmax hε A QA hA QV hV bad fun z ℓ hf hv hb ↦
    ⟨hbad z ℓ hf hv hb, not_false⟩

/-- **The random-oracle theorem for an event that implies doom, with an acceptance predicate**:
for a certificate `C : CertG P G`, if, for every statement and proof the statement's seeded
verifier accepts with the queries answered by the cache, the event `bad` gives a doomed boundary
prefix of the extracted history and the extracted history failing `G`, the probability that the
verifier accepts while `bad` holds is at most `romSound`'s bound. -/
theorem romSound_of_impG {X : Type} (P : VerifierProgram Bool) {G : List Ev → Prop}
    (C : CertG P G) (σ : Seeds X) (hroot : ∀ x, RootOk P (σ.root x)) (hfit : RowsFit P) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (QV : ℕ) (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV)
    (bad : X × Proof → KeccakCalls.QueryCache → Prop)
    (hbad : ∀ z c, verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (σ.seed z.1)
      (nodeAt P (σ.root z.1)) z.2 = some true → bad z c → Doomed C σ z c ∧
        ¬ G (extractedFrom (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (σ.seed z.1)
          (nodeAt P (σ.root z.1)) (σ.root z.1) z.2)) :
    Pr{let z ← romExperiment A (verifierFam σ P)}[z.1.2 = true ∧ bad z.1.1 z.2] ≤
      (QA + QV : ℕ) * εmax + failBound σ.refsOf (QA + QV) := by
  rw [prEvent_romExperiment_eq_logExperiment A (verifierFam σ P)
    fun r c ↦ r.2 = true ∧ bad r.1 c]
  exact romSound_logG P C σ hroot hfit εmax hε A QA hA QV hV (fun z ℓ ↦ bad z (cacheOf ℓ))
    fun z ℓ _ hv hb ↦ hbad z (cacheOf ℓ) hv hb

/-- **The random-oracle theorem for an event that implies doom**: if, for every statement and
proof the statement's seeded verifier accepts with the queries answered by the cache, the event
`bad` implies that a boundary prefix of the extracted history is doomed, the probability that the
verifier accepts while `bad` holds is at most `romSound`'s bound. -/
theorem romSound_of_imp {X : Type} (P : VerifierProgram Bool) (C : Cert P) (σ : Seeds X)
    (hroot : ∀ x, RootOk P (σ.root x)) (hfit : RowsFit P) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (QV : ℕ) (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV)
    (bad : X × Proof → KeccakCalls.QueryCache → Prop)
    (hbad : ∀ z c, verify (fun x ↦ c (.inl x)) (fun s ↦ c (.inr s)) (σ.seed z.1)
      (nodeAt P (σ.root z.1)) z.2 = some true → bad z c → Doomed C σ z c) :
    Pr{let z ← romExperiment A (verifierFam σ P)}[z.1.2 = true ∧ bad z.1.1 z.2] ≤
      (QA + QV : ℕ) * εmax + failBound σ.refsOf (QA + QV) :=
  romSound_of_impG P C σ hroot hfit εmax hε A QA hA QV hV bad fun z c hv hb ↦
    ⟨hbad z c hv hb, not_false⟩

/-- **The random-oracle theorem of the compiled verifier.** For a verifier program `P` with a
doom certificate `C`, whose commitments' rows fit their leaves (`RowsFit`), a family of seedings
`σ` whose roots are roots of `P`, an adversary `A`
making at most `QA` queries that outputs a statement and a proof, and a compiled verifier making
at most `QV` queries on every statement and proof, the probability that the verifier accepts
while some boundary prefix of its extracted history is doomed is at most
`(QA + QV) · εmax + failBound σ.refsOf (QA + QV)`, where `εmax` bounds every escape bound of the
certificate discounted by the proof of work before it. -/
theorem romSound {X : Type} (P : VerifierProgram Bool) (C : Cert P) (σ : Seeds X)
    (hroot : ∀ x, RootOk P (σ.root x)) (hfit : RowsFit P) (εmax : ℝ≥0∞)
    (hε : ∀ h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * C.ε h ≤ εmax)
    (A : OracleComp KeccakCalls (X × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (QV : ℕ) (hV : ∀ z, IsTotalQueryBound (verifierFam σ P z) QV) :
    Pr{let z ← romExperiment A (verifierFam σ P)}[z.1.2 = true ∧ Doomed C σ z.1.1 z.2] ≤
      (QA + QV : ℕ) * εmax + failBound σ.refsOf (QA + QV) :=
  romSound_of_imp P C σ hroot hfit εmax hε A QA hA QV hV (Doomed C σ) fun _ _ _ h ↦ h

end
end LeanVM.Protocol.Compile.Rom
