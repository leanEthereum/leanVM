module

public import LeanVM.Pcs.Sound.TViolW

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
  sorry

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
    (hfold : FoldExact dom (d + 1) A g (fun u x ↦ g u x + F u x) exc)
    (hv : TViolW κ dom F W μ A d) :
    (univ.filter fun γ : E ↦
        ¬ TViolW κ dom (fun u x ↦ g u x + γ * F u x) W (μStar + γ * μ) A d).card ≤
      (tlist dom (pairWord g F) A d).card + exc := by
  sorry

end
end LeanPcs
