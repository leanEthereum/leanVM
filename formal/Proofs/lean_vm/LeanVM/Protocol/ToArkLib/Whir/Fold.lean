/-
  LeanVM.Protocol.ToArkLib.Whir.Fold

  The fold of interleaved words by exact line agreement: outside few challenges, every tuple of
  polynomials agreeing with the fold on a set is the fold of a pair agreeing with the halves on the
  same set. Candidate for ArkLib.
-/

module

public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.Johnson.Agreement
public import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.LineToAffine

/-!
# Folding by exact line agreement

Annex B of the leanVM specification (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`),
`lem:fold-list`, in the per-agreement-set form the agreement-set extractor descends by. An
interleaved word with lanes `ρ` and halves `f`, `g` folds at `s` to `(1 − s) f + s g`, lane by
lane.

* `exists_pair_of_lineExact`: if the Reed-Solomon code of degree below `k` has ArkLib's uniform
  exact line agreement `ReedSolomon.LineExactAgreementBound domain k A B`, at most `|ρ| ⌊B⌋₊`
  challenges `s` are exceptional, and for every other `s` every tuple `P` of degree below `k`
  agreeing with the fold on a set `S` of at least `A` columns is `(1 − s) P₀ + s P₁` for a pair of
  degree below `k` agreeing with `(f, g)` on all of `S`. The exceptional set is the union of the
  lanes' (the row-union factor `|ρ|`); each lane's line is `f + s (g − f)`.
* `lineExactAgreementBound_mono_threshold`: a larger threshold keeps the bound.
* `lineExactAgreementBound_johnson`: ArkLib's Johnson count as uniform exact line agreement, at the
  threshold `⌈(√ρ₋ + η) n⌉₊` with `ρ₋ = D / n`.
-/

namespace LeanVM.Protocol.Whir

open Finset Polynomial ReedSolomon.HiddenDerivative

@[expose] public section

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]

/-- A union of per-lane exceptional sets of at most `B` challenges each has at most `|R| ⌊B⌋₊`
elements. -/
theorem card_biUnion_le_floor {G R : Type*} [DecidableEq G] [Fintype R] (ex : R → Finset G) {B : ℝ}
    (hex : ∀ u, ((ex u).card : ℝ) ≤ B) : (univ.biUnion ex).card ≤ Fintype.card R * ⌊B⌋₊ :=
  (Finset.card_biUnion_le).trans <| by
    simpa using Finset.sum_le_card_nsmul univ (fun u ↦ (ex u).card) ⌊B⌋₊
      fun u _ ↦ Nat.le_floor (hex u)

/-- A larger threshold keeps a uniform exact line agreement bound. -/
theorem lineExactAgreementBound_mono_threshold {domain : ι ↪ F} {k A A' : ℕ} {B : ℝ}
    (h : ReedSolomon.LineExactAgreementBound domain k A B) (hA : A ≤ A') :
    ReedSolomon.LineExactAgreementBound domain k A' B := fun f g ↦
  (h f g).imp fun _ hex ↦ ⟨hex.1, fun z hz P hP hagree ↦ hex.2 z hz P hP (hA.trans hagree)⟩

/-- **The fold by exact line agreement, per agreement set** (Annex B, `lem:fold-list`): outside at
most `|ρ| ⌊B⌋₊` challenges, a tuple of degree below `k` agreeing with the fold `(1 − s) f + s g`
on a set of at least `A` columns is the fold of a pair of degree below `k` agreeing with `(f, g)`
on that set. -/
theorem exists_pair_of_lineExact (domain : ι ↪ F) {k A : ℕ} {B : ℝ}
    (hline : ReedSolomon.LineExactAgreementBound domain k A B) {ρ : Type*} [Fintype ρ]
    (f g : ρ → ι → F) :
    ∃ ex : Finset F, ex.card ≤ Fintype.card ρ * ⌊B⌋₊ ∧ ∀ s ∉ ex, ∀ (P : ρ → F[X]) (S : Finset ι),
      A ≤ S.card → (∀ u, (P u).degree < k) →
      (∀ u, ∀ x ∈ S, (P u).eval (domain x) = (1 - s) * f u x + s * g u x) →
      ∃ P₀ P₁ : ρ → F[X], (∀ u, (P₀ u).degree < k) ∧ (∀ u, (P₁ u).degree < k) ∧
        (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (domain x) = f u x ∧ (P₁ u).eval (domain x) = g u x := by
  classical
  choose ex hexcard hex using fun u : ρ ↦ hline (f u) (fun x ↦ g u x - f u x)
  refine ⟨univ.biUnion ex, card_biUnion_le_floor ex hexcard, fun s hs P S hS hP hagree ↦ ?_⟩
  simp only [mem_biUnion, mem_univ, true_and, not_exists] at hs
  have hline_eq (u : ρ) (x : ι) : (1 - s) * f u x + s * g u x = f u x + s * (g u x - f u x) := by
    ring
  have hdec : ∀ u, ∃ Q₀ Q₁ : F[X], Q₀.degree < k ∧ Q₁.degree < k ∧ P u = Q₀ + C s * Q₁ ∧
      ∀ x ∈ S, Q₀.eval (domain x) = f u x ∧ Q₁.eval (domain x) = g u x - f u x := by
    intro u
    have hsub : S ⊆ ReedSolomon.polynomialAgreementSet domain
        (fun x ↦ f u x + s * (g u x - f u x)) (P u) := fun x hx ↦ by
      rw [ReedSolomon.mem_polynomialAgreementSet, hagree u x hx, hline_eq]
    obtain ⟨Q₀, Q₁, hQ₀, hQ₁, hPeq, hset⟩ :=
      hex u s (hs u) (P u) (hP u) (hS.trans (card_le_card hsub))
    refine ⟨Q₀, Q₁, hQ₀, hQ₁, hPeq, fun x hx ↦ ?_⟩
    have hmem := hsub hx
    rw [hset, ReedSolomon.mem_commonPolynomialAgreementSet] at hmem
    exact hmem
  choose Q₀ Q₁ hQ₀ hQ₁ hPeq hQ using hdec
  refine ⟨Q₀, fun u ↦ Q₀ u + Q₁ u, hQ₀, fun u ↦ (degree_add_le _ _).trans_lt
    (max_lt (hQ₀ u) (hQ₁ u)), fun u ↦ ?_, fun u x hx ↦ ⟨(hQ u x hx).1, ?_⟩⟩
  · rw [hPeq u]
    ring
  · rw [eval_add, (hQ u x hx).1, (hQ u x hx).2]
    ring

/-- **ArkLib's Johnson line count as uniform exact line agreement.** For the Reed-Solomon code of
dimension `D + 1` on `n` points with `1 ≤ D ≤ n - 2` and `0 < η`, every pair of words has at most
`johnsonExceptionCount n D ⌈a n⌉₊ η` exceptional challenges at the threshold `⌈a n⌉₊`,
`a = √(D / n) + η`. The counting core of `ReedSolomon.mcaError_affineLine_johnson_le`. -/
theorem lineExactAgreementBound_johnson {n D : ℕ} {η : ℝ} (domain : Fin n ↪ F) (hD : 1 ≤ D)
    (hDn : D ≤ n - 2) (hη : 0 < η) :
    ReedSolomon.LineExactAgreementBound domain (D + 1) ⌈johnsonAgreement n D η * n⌉₊
      (johnsonExceptionCount n D ⌈johnsonAgreement n D η * n⌉₊ η) := by
  intro f g
  obtain ⟨ex, hcard, hgood⟩ :=
    ReedSolomon.exists_johnson_line_exactCorrelatedPair_ceil domain f g hD hDn hη
  refine ⟨ex, hcard, fun z hz P hP hagree ↦ ?_⟩
  obtain ⟨pair, hp0, hp1, heq, hset⟩ := hgood z hz P hP (by convert hagree)
  refine ⟨pair.1, pair.2, hp0, hp1, ?_, ?_⟩
  · simpa [ReedSolomon.correlatedPairSpecialization] using heq
  · ext i
    have hi := congrArg (i ∈ ·) hset
    simp only [ReedSolomon.mem_polynomialAgreementSet, ReedSolomon.mem_commonPolynomialAgreementSet,
      eq_iff_iff] at hi ⊢
    simpa using hi

end
end LeanVM.Protocol.Whir
