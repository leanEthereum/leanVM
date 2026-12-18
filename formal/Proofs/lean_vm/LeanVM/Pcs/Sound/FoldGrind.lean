module

public import Spec.Schemes.LeanPcsVerifier
public import LeanVM.Protocol.Whir.Sound.Spec

/-!
# The fold rounds of leanPCS, specified

A level's fold rounds in leanPCS (`LeanPcs.foldRounds`) are leanVM's, a proof of work before each
challenge `α`. Their doom is leanVM's (`LeanVM.Protocol.Whir.Sound.RoundInv`, Annex B's
`thm:rbr`), with two differences in the count of a round's bad challenges:

* **no factor for the lanes.** A round folds an interleaved code, and the exceptional challenges
  of its exact line agreement are those of one pair of words of a code over an extension field:
  `eFoldI P mca = (2 L + mca)/|E|` (`RoundBoundsI`), where leanVM's `eFold` pays `2^(ℓ−1) mca`;
* **the grind.** The round's escape is held to `εmax` after its proof of work of `bits` bits,
  `2^-bits · eFoldI ≤ εmax`.

`foldRoundsSpecG`: the rounds keep `RoundInv` and return in it with all their challenges.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound VerifierProgram Finset

/-! ## The program -/

/-- A fold round: the round polynomial, the grind, the challenge, then the rounds left. -/
theorem foldRounds_succ (bits : ℕ) (claim : E) (n : ℕ) :
    foldRounds bits (n + 1) claim =
      sumcheckRoundPoly 3 claim none >>= fun message ↦
        grindProofOfWork bits >>= fun _ ↦ sampleChallenge >>= fun c ↦
          foldRounds bits n (polyEval message c) >>= fun r ↦
            VerifierProgram.ret (c :: r.1, r.2) := by
  rw [foldRounds]
  simp only [bind_eq]
  rfl

/-- No round: the claim, with no challenge. -/
theorem foldRounds_zero (bits : ℕ) (claim : E) :
    foldRounds bits 0 claim = VerifierProgram.ret ([], claim) := rfl

/-! ## The bounds of a level's rounds -/

/-- A fold round's escape, the code interleaved: `(2 L + mca)/|E|`, `L` the level's list bound
and `mca` the exceptional challenges of one pair of words. -/
noncomputable def eFoldI (P : LevelCode) (mca : ℕ) : ENNReal :=
  ((2 * P.listMax + mca : ℕ) : ENNReal) / Fintype.card E

/-- **The fold-round lemma's hypotheses at a level** that grinds `bits` bits before a fold
challenge: exact line agreement of its code at its threshold over every field, with `mca`
exceptional challenges per pair of words, the threshold above the degree, the Johnson gap of its
list, and the rounds' escape within `εmax` after the grind; void at a level that does not fold. -/
structure RoundBoundsI (P : LevelCode) (bits : ℕ) (εmax : ENNReal) where
  /-- The exceptional challenges per pair of words. -/
  mca : ℕ
  /-- The exact line agreement, over every field. -/
  hline : 1 ≤ P.ℓ → ∀ (F' : Type) [Field F'] [DecidableEq F'] (dom' : Fin P.n ↪ F'),
    ReedSolomon.LineExactAgreementBound dom' (2 ^ P.κ) P.A mca
  /-- The threshold exceeds the degree. -/
  hthr : 1 ≤ P.ℓ → P.deg < P.A
  /-- The list's Johnson gap. -/
  gap : 1 ≤ P.ℓ → P.n * P.deg < P.A * P.A
  /-- A round's escape after its grind. -/
  eF : 1 ≤ P.ℓ → (2 : ENNReal)⁻¹ ^ bits * eFoldI P mca ≤ εmax

variable {μ ℓ₀ : ℕ} {w : List E → E} {i : ℕ} {P : LevelCode} {pre : ℕ}
  {B : List (ℕ × ℕ × Word) → TPred} {bits : ℕ}

set_option warningAsError false in -- TODO(M): remove with the `sorry`
/-- **The fold-round lemma for an interleaved code, counting form.** From the invariant and exact
line agreement at `(d + 1, A)` over every field, with `mca` exceptional challenges per pair of
words, at most `2 L + mca` challenges leave the fold escaping the invariant. -/
theorem card_foldEsc_le_interleaved {n m : ℕ} (κ : ℕ) (dom : Fin n ↪ E)
    (Q : (Fin (m + 1) → Bool) → Fin n → E) (Φ : List E → E) (σ : E) (A d : ℕ) {mca : ℕ}
    (hline : ∀ (F' : Type) [Field F'] [DecidableEq F'] (dom' : Fin n ↪ F'),
      ReedSolomon.LineExactAgreementBound dom' (d + 1) A mca)
    (hdA : d < A) (hΦ : IsMultiaffine (m + 1 + κ) Φ)
    {B : ((Fin (m + 1) → Bool) → Polynomial E) → Prop} (hv : TViol κ dom Q Φ σ A d B)
    {quad : List E} (hq : QuadOK quad σ) :
    (foldEsc κ dom Q Φ A d B quad).card ≤ 2 * (tlist dom Q A d).card + mca := by
  sorry -- TODO(M): `Protocol/Whir/Sound/FoldRound.lean`, from `exists_pair_of_lineExact_interleaved`

open Classical in
/-- **A round's escapes**: from the invariant, every round polynomial with `q(0) + q(1)` the claim
leaves at most `2 L + mca` challenges after which the invariant fails with one more round. -/
theorem card_foldEsc_round_leI {εmax : ENNReal} (RB : RoundBoundsI P bits εmax)
    (hw : IsMultiaffine μ w) (hℓ₀ : ℓ₀ ≤ μ) (s : WhirState) (alphas : List E)
    (hj : alphas.length < P.ℓ) (cs : List (ℕ × ℕ × Word))
    (hI : RoundInv μ ℓ₀ w i P pre B s alphas cs) {quad : List E} (hq : QuadOK quad s.claim) :
    (foldEsc P.κ P.dom (rowsOf (P.ℓ - (alphas.length + 1) + 1)
      (foldsA alphas (laneO i cs P.n))) (runW w ℓ₀ s) P.A P.deg
      (roundPred i P B alphas cs (P.ℓ - (alphas.length + 1) + 1)) quad).card ≤
      2 * P.listMax + RB.mca := by
  obtain ⟨hlen, -, hκ, hg, hv⟩ := hI
  set m := P.ℓ - (alphas.length + 1) with hm
  have h1 : 1 ≤ P.ℓ := by omega
  have hma : IsMultiaffine (m + 1 + P.κ) (runW w ℓ₀ s) := by
    have := isMultiaffine_runW hw hℓ₀ s (by omega) hg
    rwa [show μ - s.alphas.length = m + 1 + P.κ by omega] at this
  have hv' : TViol P.κ P.dom (rowsOf (m + 1) (foldsA alphas (laneO i cs P.n)))
      (runW w ℓ₀ s) s.claim P.A P.deg (roundPred i P B alphas cs (m + 1)) := by
    rw [← tviol_rowsOf_congr (B := roundPred i P B alphas cs)
      (show P.ℓ - alphas.length = m + 1 by omega)]
    exact hv
  have hline : ∀ (F' : Type) [Field F'] [DecidableEq F'] (dom' : Fin P.n ↪ F'),
      ReedSolomon.LineExactAgreementBound dom' (P.deg + 1) P.A RB.mca := by
    rw [show P.deg + 1 = 2 ^ P.κ from Nat.sub_add_cancel Nat.one_le_two_pow]
    exact RB.hline h1
  exact (card_foldEsc_le_interleaved P.κ P.dom _ _ s.claim _ _ hline (RB.hthr h1) hma hv' hq).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_tlist_le_jl _ _ _ _ (RB.gap h1))) _)

/-! ## The specification -/

/-- The events of a proof of work leave the commitments as they are. -/
theorem commits_append_grindEvs (h : List Ev) (b : ℕ) :
    commits (h ++ Spec.grindEvs b) = commits h := by
  unfold Spec.grindEvs
  split_ifs <;> simp

variable (μ ℓ₀ w i P pre B) in
open Classical in
/-- **The fold rounds' specification**: from the invariant after `alphas`, `n` more rounds keep it
and return it with their `α`s appended, each round's `α` escaping at most `eFoldI P mca`, held to
`εmax` after the round's grind of `bits` bits. -/
noncomputable def foldRoundsSpecG {εmax : ENNReal} (X : CInv) (hw : IsMultiaffine μ w)
    (hℓ₀ : ℓ₀ ≤ μ) (RB : RoundBoundsI P bits εmax) :
    (n : ℕ) → (s : WhirState) → (alphas : List E) → alphas.length + n = P.ℓ →
      Spec (foldRounds bits n s.claim)
        (fun h ↦ RoundInv μ ℓ₀ w i P pre B s alphas (commits h) ∧ X (commits h))
        (fun r h ↦ (RoundInv μ ℓ₀ w i P pre B (roundsSt s r) (alphas ++ r.1) (commits h) ∧
          X (commits h)) ∧ r.1.length = n) εmax 0 0
  | 0, s, alphas, _ => (Spec.ret ([], s.claim)).mono
      (fun _ h ↦ ⟨by simpa [roundsSt] using h, rfl⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | n + 1, s, alphas, hn =>
    let I : CInv := fun cs ↦ RoundInv μ ℓ₀ w i P pre B s alphas cs ∧ X cs
    have h1 : 1 ≤ P.ℓ := by omega
    have hF : (2 : ENNReal)⁻¹ ^ bits * (eFoldI P RB.mca + 0) ≤ εmax := by
      simpa using RB.eF h1
    Spec.congr (foldRounds_succ bits s.claim n).symm <|
    (roundPolyInv I s.claim (T := if bits = 0 then eFoldI P RB.mca + 0 else 0) (by
      split_ifs with hb
      · simpa [hb] using hF
      · exact zero_le)).bind' fun quad ↦
    (Spec.grindP (Pre := fun h ↦ QuadOK quad s.claim ∧ I (commits h))
        (Post := fun _ h ↦ QuadOK quad s.claim ∧ I (commits h)) bits
        (fun h₀ hp ↦ by rwa [commits_append_grindEvs]) hF).bind' fun _ ↦
    (Spec.sampleE (Pre := fun h ↦ QuadOK quad s.claim ∧ I (commits h))
        (Post := fun α h ↦ RoundInv μ ℓ₀ w i P pre B (stepSt s α (polyEval quad α))
          (alphas ++ [α]) (commits h) ∧ X (commits h)) (εmax := εmax) (T := 0) (eFoldI P RB.mca)
        fun h₀ hp ↦ by
          rw [eFoldI, ENNReal.div_eq_inv_mul]
          refine mul_le_mul' le_rfl (Nat.cast_le.mpr ((card_le_card fun α hα ↦ ?_).trans
            (card_foldEsc_round_leI RB hw hℓ₀ s alphas (by omega) _ hp.2.1 hp.1)))
          obtain ⟨hq, ⟨hlen, -, hκ, hg, -⟩, hX⟩ := hp
          simp only [mem_filter, mem_univ, true_and, commits_append_sample] at hα
          by_contra hT
          exact hα ⟨roundInv_step s alphas quad α _ hlen (by omega) hκ hg hT, hX⟩).bind' fun α ↦
    ((foldRoundsSpecG X hw hℓ₀ RB n (stepSt s α (polyEval quad α)) (alphas ++ [α])
        (by simp; omega)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦
      (Spec.ret (α :: r.1, r.2)).mono
        (fun _ h ↦ ⟨by simpa [roundsSt_step] using h.1, by simp [h.2]⟩) (fun _ _ h ↦ h) le_rfl
        le_rfl le_rfl

end LeanPcs
