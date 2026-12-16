module

public import LeanVM.Pcs.Sound.TViolW
import LeanVM.Protocol.ToArkLib.Whir.Counting
import Mathlib.Tactic.LinearCombination

/-!
# Batching with the mask, and the base case's line

Two steps of leanPCS's round-by-round analysis that leanVM's WHIR does not have, as counts of bad
challenges.

* **The batching challenge `ε`** (ZOOK Theorem 6.3 and Lemma 6.6, the batching with the mask sum).
  Before `ε`, every tuple of the list violates one of `J` claims `(W_j, μ_j)`. The prover sends the
  mask sum `μ̃`; after `ε` the weight is `sl + Σ_j ε^(j+1) W_j` (`batchW`, `sl` the mask weight)
  and the target `μ̃ + Σ_j ε^(j+1) μ_j`. A tuple satisfies the batched claim only at a root of a
  nonzero polynomial of degree at most `J` in `ε`, so at most `J L` challenges are bad
  (`card_batchEsc_le`). A level after the first batches one claim (`J = 1`, at most `L`); level `0`
  batches three, by `1, ε, ε²` after the factor `ε` (`J = 3`, at most `3 L`).
* **The base case's `γ*`** (ZOOK Lemma 7.4). The last level's folded word `F` (whose list violates
  `(W, μ)`) and the mask lane `g`; the prover sends `μ*` and discloses `answer = g + γ* F`. The
  line is `(1 - γ*) g + γ* (g + F)`, so exact folding of `(g, g + F)` with `exc` exceptional
  challenges splits a tuple close to the answer into `G + γ* U`, `(G, U)` in the list of the
  two-row word `(g, F)` (`pairWord`), and the claim `μ* + γ* μ` meets `⟨W, G⟩ + γ* ⟨W, U⟩` at one
  `γ*` at most per pair. At most `L₂ + exc` challenges are bad (`card_gammaEsc_le`), `L₂` the list
  of `pairWord g F`, which the Johnson bound counts as any list (`card_tlist_le_jl`).
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  Polynomial Finset

@[expose] public section

variable {n m κ : ℕ}

/-! ## The batching challenge -/

/-- The batched weight `sl + Σ_j ε^(j+1) W_j`. -/
def batchW {J : ℕ} (sl : List E → (Fin κ → Bool) → E) (W : Fin J → List E → (Fin κ → Bool) → E)
    (ε : E) : List E → (Fin κ → Bool) → E :=
  fun r c ↦ sl r c + ∑ j, ε ^ (j.val + 1) * W j r c

/-- The batched target `μ̃ + Σ_j ε^(j+1) μ_j`. -/
def batchT {J : ℕ} (maskSum : E) (μ : Fin J → E) (ε : E) : E :=
  maskSum + ∑ j, ε ^ (j.val + 1) * μ j

/-- The batched claim is the mask's claim plus the claims' claims times the powers of `ε`. -/
theorem tclaimW_batchW {J : ℕ} (sl : List E → (Fin κ → Bool) → E)
    (W : Fin J → List E → (Fin κ → Bool) → E) (ε : E) (U : (Fin m → Bool) → E[X]) :
    tclaimW κ (batchW sl W ε) U = tclaimW κ sl U + ∑ j, ε ^ (j.val + 1) * tclaimW κ (W j) U := by
  have h := tclaimW_add sl (fun r c ↦ ∑ j, ε ^ (j.val + 1) * W j r c) U
  rw [tclaimW_sum] at h
  simp only [tclaimW_const_mul] at h
  exact h

open Classical in
/-- **The batching challenge with the mask.** If every tuple of the list of `Q` at `(A, d)`
violates one of the claims `(W_j, μ_j)`, at most `J L` challenges `ε` leave a tuple of the list
satisfying the batched claim `(sl + Σ_j ε^(j+1) W_j, μ̃ + Σ_j ε^(j+1) μ_j)`, for every mask weight
`sl` and mask sum `μ̃`. -/
theorem card_batchEsc_le (dom : Fin n ↪ E) (Q : (Fin m → Bool) → Fin n → E) (A d : ℕ) {J : ℕ}
    (W : Fin J → List E → (Fin κ → Bool) → E) (μ : Fin J → E)
    (sl : List E → (Fin κ → Bool) → E) (maskSum : E)
    (hv : ∀ U : (Fin m → Bool) → E[X], DegLE d U → A ≤ (agreeT dom U Q).card →
      ∃ j, tclaimW κ (W j) U ≠ μ j) :
    (univ.filter fun ε : E ↦
        ¬ TViolW κ dom Q (batchW sl W ε) (batchT maskSum μ ε) A d).card ≤
      J * (tlist dom Q A d).card := by
  have hcount : (univ.filter fun ε ↦ ∃ U ∈ tlist dom Q A d,
      tclaimW κ (batchW sl W ε) U = batchT maskSum μ ε).card ≤ (tlist dom Q A d).card * J := by
    refine card_filter_exists_le _ _ fun U hU ↦ ?_
    obtain ⟨hd, hag⟩ := (mem_tlist _ _ _ _ _).mp hU
    obtain ⟨j, hj⟩ := hv U hd hag
    let dc : Fin (J + 1) → E :=
      Fin.cons (tclaimW κ sl U - maskSum) fun j ↦ tclaimW κ (W j) U - μ j
    have hdc : ∃ t, dc t ≠ 0 := ⟨j.succ, by simpa [dc, sub_eq_zero] using hj⟩
    refine (card_le_card fun ε hε ↦ ?_).trans ((card_powerBatch_eq_zero_le dc hdc).trans (by simp))
    simp only [mem_filter, mem_univ, true_and] at hε ⊢
    rw [tclaimW_batchW, batchT, ← sub_eq_zero] at hε
    rw [← hε, Fin.sum_univ_succ]
    have hj (j : Fin J) : dc j.succ * ε ^ (j.succ : ℕ) =
        ε ^ (j.val + 1) * tclaimW κ (W j) U - ε ^ (j.val + 1) * μ j := by
      simp only [dc, Fin.cons_succ, Fin.val_succ]
      ring
    simp only [hj, Finset.sum_sub_distrib, dc, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one]
    ring
  refine (card_le_card fun ε hε ↦ ?_).trans (hcount.trans (by rw [mul_comm]))
  simp only [TViolW, mem_filter, mem_univ, true_and, not_forall, not_not] at hε ⊢
  obtain ⟨U, hU, hag, hc⟩ := hε
  exact ⟨U, (mem_tlist _ _ _ _ _).mpr ⟨hU, hag⟩, hc⟩

/-! ## The base case's line -/

/-- The two-row word `(g, F)`: lane `(false, u)` is `g_u`, lane `(true, u)` is `F_u`. -/
def pairWord (g F : (Fin m → Bool) → Fin n → E) : Bool × (Fin m → Bool) → Fin n → E :=
  fun v ↦ if v.1 then F v.2 else g v.2

open Classical in
/-- **The base case's `γ*`** (ZOOK Lemma 7.4). If every tuple of the list of `F` at `(A, d)`
violates `(W, μ)` and the line `(g, g + F)` folds exactly with `exc` exceptional challenges, at
most `L₂ + exc` challenges `γ*` leave a tuple of degree at most `d` agreeing with `g + γ* F` on at
least `A` columns and satisfying `(W, μ* + γ* μ)`, for every `μ*`; `L₂` is the list of the
two-row word `(g, F)`. -/
theorem card_gammaEsc_le (dom : Fin n ↪ E) (g F : (Fin m → Bool) → Fin n → E) (A d : ℕ)
    (W : List E → (Fin κ → Bool) → E) (μ μStar : E) {exc : ℕ}
    (hfold : FoldExact dom (d + 1) A g (g + F) exc)
    (hv : TViolW κ dom F W μ A d) :
    (univ.filter fun γ : E ↦
        ¬ TViolW κ dom (fun u x ↦ g u x + γ * F u x) W (μStar + γ * μ) A d).card ≤
      (tlist dom (pairWord g F) A d).card + exc := by
  obtain ⟨ex, hex, hgood⟩ := hfold
  have hB : (univ.filter fun γ ↦ ∃ T ∈ tlist dom (pairWord g F) A d,
      tclaimW κ W (fun u ↦ T (false, u)) + γ * tclaimW κ W (fun u ↦ T (true, u)) =
        μStar + γ * μ).card ≤ (tlist dom (pairWord g F) A d).card := by
    refine (card_filter_exists_le _ _ (N := 1) fun T hT ↦ ?_).trans (by simp)
    obtain ⟨hd, hag⟩ := (mem_tlist _ _ _ _ _).mp hT
    have hU : tclaimW κ W (fun u ↦ T (true, u)) ≠ μ := hv _ (fun u ↦ hd _)
      (hag.trans (card_le_card fun x hx ↦ by
        rw [mem_agreeT] at hx ⊢
        intro u
        simpa [pairWord] using hx (true, u)))
    refine Finset.card_le_one.mpr fun γ₁ h₁ γ₂ h₂ ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have h : (γ₁ - γ₂) * (tclaimW κ W (fun u ↦ T (true, u)) - μ) = 0 := by
      linear_combination h₁ - h₂
    rcases mul_eq_zero.mp h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd (sub_eq_zero.mp h) hU
  refine (card_le_card fun γ hγ ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add hB hex))
  rw [mem_union]
  by_cases hγex : γ ∈ ex
  · exact Or.inr hγex
  refine Or.inl ?_
  simp only [TViolW, mem_filter, mem_univ, true_and, not_forall, not_not] at hγ ⊢
  obtain ⟨P, hP, hag, hc⟩ := hγ
  obtain ⟨P₀, P₁, hP₀, hP₁, hPeq, hS⟩ := hgood γ hγex P _ hag
    (fun u ↦ by exact_mod_cast degree_lt_of_natDegree_le (hP u))
    (fun u x hx ↦ by
      rw [((mem_agreeT _ _ _ _).mp hx) u, Pi.add_apply, Pi.add_apply]
      ring)
  have hd₀ : DegLE d P₀ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₀ u); omega
  have hd₁ : DegLE d P₁ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₁ u); omega
  let T : Bool × (Fin m → Bool) → E[X] := fun v ↦ bif v.1 then P₁ v.2 - P₀ v.2 else P₀ v.2
  have hsub : agreeT dom P (fun u x ↦ g u x + γ * F u x) ⊆ agreeT dom T (pairWord g F) :=
    fun x hx ↦ by
      rw [mem_agreeT]
      rintro ⟨b, u⟩
      have h := hS u x hx
      cases b
      · simpa [T, pairWord] using h.1
      · simp [T, pairWord, eval_sub, h.1, h.2]
  refine ⟨T, (mem_tlist _ _ _ _ _).mpr ⟨?_, hag.trans (card_le_card hsub)⟩, ?_⟩
  · rintro ⟨b, u⟩
    cases b
    · exact hd₀ u
    · exact (natDegree_sub_le _ _).trans (max_le (hd₁ u) (hd₀ u))
  · have hPeq' : P = fun u ↦ P₀ u + C γ * (P₁ u - P₀ u) := funext fun u ↦ by
      rw [hPeq u]
      ring
    rw [← hc, hPeq', tclaimW_add_C_mul]
    rfl

end
end LeanPcs
