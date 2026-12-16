module

public import LeanVM.Protocol.Whir.Sound.FoldRound

/-!
# The invariant with a weight table, and a fold round

leanPCS's round-by-round invariant (ZOOK, ePrint 2026/391, Theorem 9.8; leanVM's Annex B,
`thm:rbr`, for the deployed form). A word `Q : (Fin m → Bool) → Fin n → E` has `2^m` lanes; a
tuple `U` of polynomials, one per lane, is held to a claim through the novel-basis coefficients of
its lanes (`lowMsg κ`, cells `Fin κ → Bool`). leanPCS's lanes have degree `laneLen - 1`, not
`2^κ - 1`, so a cell at or beyond `laneLen` has coefficient `0` on every tuple of the list, and its
weight is irrelevant.

* `claimW Wt g = Σ_u Σ_c Wt(u, c)·g(u, c)`: the weight `Wt` takes the lane bits as a list (the fold
  binds them from the first) and the cell as a cube point. It needs to be affine only in the lane
  bits: on the cells it is an arbitrary table (the glued `eq` weights, the aux weights, the mask
  weight `sl_U`).
* `tclaimW κ Wt U`: the weight against a tuple, `claimW` of its lanes' coefficients, and
  `TViolW κ dom Q Wt σ A d`: every tuple of degree at most `d` agreeing with `Q` on at least `A`
  columns violates `(Wt, σ)`.
* `card_sumcheckW_bad_le`: the sumcheck step for such weights.
* `FoldExact dom k A f g exc`: outside `exc` challenges `s`, every tuple of degree below `k`
  agreeing with `(1 - s) f + s g` on a set of at least `A` columns is the fold of a pair agreeing
  with `(f, g)` on that set. Exact line agreement gives it with `exc = |ρ| ⌊B⌋₊`
  (`foldExact_of_lineExact`, the lane factor); a mutual correlated agreement theorem for
  interleaved codes would give it with `exc` its own count.
* `card_foldEscW_le`: **the fold round.** From `TViolW` and `FoldExact` for the two halves, at most
  `2 L + exc` challenges `α` leave the fold escaping the invariant, `L` the list of `Q`.
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
  Polynomial Finset

@[expose] public section

/-! ## Weighted claims -/

/-- The weight table `Wt` against a message on `m` lane variables and `κ` cell variables:
`Σ_u Σ_c Wt(u, c)·g(u, c)`, the lane bits given to `Wt` as a list. -/
def claimW {m κ : ℕ} (Wt : List E → (Fin κ → Bool) → E) (g : (Fin m → Bool) → (Fin κ → Bool) → E) :
    E :=
  ∑ u, ∑ c, Wt (bitsL u) c * g u c

/-- The weight table `Wt` against a tuple: `claimW` of the low parts of its lanes. -/
noncomputable def tclaimW {m : ℕ} (κ : ℕ) (Wt : List E → (Fin κ → Bool) → E)
    (U : (Fin m → Bool) → E[X]) : E :=
  claimW Wt fun u ↦ lowMsg κ (U u)

variable {n : ℕ}

/-- **The invariant** for a weight table: every tuple of degree at most `d` agreeing with `Q` on at
least `A` columns violates `(Wt, σ)`. -/
def TViolW {m : ℕ} (κ : ℕ) (dom : Fin n ↪ E) (Q : (Fin m → Bool) → Fin n → E)
    (Wt : List E → (Fin κ → Bool) → E) (σ : E) (A d : ℕ) : Prop :=
  ∀ U : (Fin m → Bool) → E[X], DegLE d U → A ≤ (agreeT dom U Q).card → tclaimW κ Wt U ≠ σ

/-- `tclaim` is the case of a weight `Φ` on lane and cell bits. -/
theorem tclaim_eq_tclaimW {m κ : ℕ} (Φ : List E → E) (U : (Fin m → Bool) → E[X]) :
    tclaim κ Φ U = tclaimW κ (fun r c ↦ Φ (r ++ bitsL c)) U := by
  sorry

/-- The claim is linear in the weight table. -/
theorem tclaimW_add {m κ : ℕ} (Wt Wt' : List E → (Fin κ → Bool) → E) (U : (Fin m → Bool) → E[X]) :
    tclaimW κ (fun r c ↦ Wt r c + Wt' r c) U = tclaimW κ Wt U + tclaimW κ Wt' U := by
  sorry

/-- The claim is linear in the weight table. -/
theorem tclaimW_const_mul {m κ : ℕ} (a : E) (Wt : List E → (Fin κ → Bool) → E)
    (U : (Fin m → Bool) → E[X]) :
    tclaimW κ (fun r c ↦ a * Wt r c) U = a * tclaimW κ Wt U := by
  sorry

/-- The claim is linear in the tuple. -/
theorem tclaimW_add_C_mul {m κ : ℕ} (Wt : List E → (Fin κ → Bool) → E)
    (G U : (Fin m → Bool) → E[X]) (s : E) :
    tclaimW κ Wt (fun u ↦ G u + C s * U u) = tclaimW κ Wt G + s * tclaimW κ Wt U := by
  sorry

/-- A higher threshold and a lower degree keep the invariant. -/
theorem TViolW.mono {m κ : ℕ} {dom : Fin n ↪ E} {Q : (Fin m → Bool) → Fin n → E}
    {Wt : List E → (Fin κ → Bool) → E} {σ : E} {A A' d d' : ℕ} (h : TViolW κ dom Q Wt σ A d)
    (hA : A ≤ A') (hd : d' ≤ d) : TViolW κ dom Q Wt σ A' d' :=
  fun U hU hag ↦ h U (fun r ↦ (hU r).trans hd) (hA.trans hag)

/-! ## The sumcheck step -/

section Honest

variable {m κ : ℕ} (Wt : List E → (Fin κ → Bool) → E)
  (g : (Fin (m + 1) → Bool) → (Fin κ → Bool) → E)

/-- The coefficients of the honest round polynomial of `g` for the weight table `Wt`, affine in its
first lane bit. -/
def honestW : Fin 3 → E :=
  let a : (Fin m → Bool) → (Fin κ → Bool) → E := fun u c ↦ Wt (0 :: bitsL u) c
  let b : (Fin m → Bool) → (Fin κ → Bool) → E := fun u c ↦ Wt (1 :: bitsL u) c
  let x : (Fin m → Bool) → (Fin κ → Bool) → E := fun u c ↦ g (Fin.cons false u) c
  let y : (Fin m → Bool) → (Fin κ → Bool) → E := fun u c ↦ g (Fin.cons true u) c
  ![∑ u, ∑ c, a u c * x u c,
    ∑ u, ∑ c, (a u c * (y u c - x u c) + x u c * (b u c - a u c)),
    ∑ u, ∑ c, (b u c - a u c) * (y u c - x u c)]

/-- The honest polynomial at `s` is the folded claim. -/
theorem honestW_eval (hW : ∀ c, IsMultiaffine (m + 1) fun r ↦ Wt r c) (s : E) :
    honestW Wt g 0 + s * (honestW Wt g 1 + s * honestW Wt g 2) =
      claimW (fun r ↦ Wt (s :: r)) (foldRows s g) := by
  sorry

/-- The honest polynomial sums to the claim. -/
theorem honestW_sum (hW : ∀ c, IsMultiaffine (m + 1) fun r ↦ Wt r c) :
    honestW Wt g 0 + (honestW Wt g 0 + 1 * (honestW Wt g 1 + 1 * honestW Wt g 2)) = claimW Wt g := by
  sorry

end Honest

/-- **The sumcheck step for a weight table.** If `g` violates `(Wt, σ)` and the prover's quadratic
`[c₀, c₁, c₂]` has `h(0) + h(1) = σ`, at most two challenges `s` let the folded message satisfy
the folded claim `(Wt(s, ·), h(s))`. -/
theorem card_sumcheckW_bad_le {m κ : ℕ} (Wt : List E → (Fin κ → Bool) → E)
    (hW : ∀ c, IsMultiaffine (m + 1) fun r ↦ Wt r c)
    (g : (Fin (m + 1) → Bool) → (Fin κ → Bool) → E) (σ c₀ c₁ c₂ : E)
    (hσ : polyEval [c₀, c₁, c₂] 0 + polyEval [c₀, c₁, c₂] 1 = σ) (hviol : claimW Wt g ≠ σ) :
    (univ.filter fun s : E ↦
        polyEval [c₀, c₁, c₂] s = claimW (fun r ↦ Wt (s :: r)) (foldRows s g)).card ≤ 2 := by
  sorry

/-! ## The fold round -/

/-- **Exact folding with `exc` exceptional challenges**: outside a set of at most `exc` challenges
`s`, every tuple of degree below `k` agreeing with `(1 - s) f + s g` on a set `S` of at least `A`
columns is `(1 - s) P₀ + s P₁` for a pair of degree below `k` agreeing with `(f, g)` on all of
`S`. -/
def FoldExact (dom : Fin n ↪ E) (k A : ℕ) {ρ : Type} (f g : ρ → Fin n → E) (exc : ℕ) : Prop :=
  ∃ ex : Finset E, ex.card ≤ exc ∧ ∀ s ∉ ex, ∀ (P : ρ → E[X]) (S : Finset (Fin n)),
    A ≤ S.card → (∀ u, (P u).degree < k) →
    (∀ u, ∀ x ∈ S, (P u).eval (dom x) = (1 - s) * f u x + s * g u x) →
    ∃ P₀ P₁ : ρ → E[X], (∀ u, (P₀ u).degree < k) ∧ (∀ u, (P₁ u).degree < k) ∧
      (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
      ∀ u, ∀ x ∈ S, (P₀ u).eval (dom x) = f u x ∧ (P₁ u).eval (dom x) = g u x

/-- Exact line agreement with `B` exceptional challenges per pair of lanes gives exact folding with
`|ρ| ⌊B⌋₊`, the lane factor. -/
theorem foldExact_of_lineExact (dom : Fin n ↪ E) {k A : ℕ} {B : ℝ}
    (hline : ReedSolomon.LineExactAgreementBound dom k A B) {ρ : Type} [Fintype ρ]
    (f g : ρ → Fin n → E) : FoldExact dom k A f g (Fintype.card ρ * ⌊B⌋₊) :=
  exists_pair_of_lineExact dom hline f g

/-- A larger exception count keeps exact folding. -/
theorem FoldExact.mono {dom : Fin n ↪ E} {k A : ℕ} {ρ : Type} {f g : ρ → Fin n → E} {exc exc' : ℕ}
    (h : FoldExact dom k A f g exc) (he : exc ≤ exc') : FoldExact dom k A f g exc' := by
  obtain ⟨ex, hex, h⟩ := h
  exact ⟨ex, hex.trans he, h⟩

section Round

variable {m : ℕ} (κ : ℕ) (dom : Fin n ↪ E) (Q : (Fin (m + 1) → Bool) → Fin n → E)
  (Wt : List E → (Fin κ → Bool) → E) (A d : ℕ)

open Classical in
/-- The challenges `α` after which the fold escapes the invariant at `(A, d)`, for the round
polynomial `quad`. -/
noncomputable def foldEscW (quad : List E) : Finset E :=
  univ.filter fun α ↦ ¬ TViolW κ dom (foldQ α Q) (fun r ↦ Wt (α :: r)) (polyEval quad α) A d

omit Q in
/-- The folded weight against a fold of a pair is the sumcheck's folded claim on its messages. -/
theorem tclaimW_fold (F G : (Fin m → Bool) → E[X]) (α : E) :
    tclaimW κ (fun r ↦ Wt (α :: r)) (fun u ↦ (1 - C α) * F u + C α * G u) =
      claimW (fun r ↦ Wt (α :: r)) (foldRows α (msgsT κ (joinT F G))) := by
  sorry

open Classical in
/-- **A fold round** (ZOOK Lemma 9.11's fold step; leanVM's `card_foldEsc_le` for weight tables):
from the invariant at `(A, d)` and exact folding of the two halves of `Q` with `exc` exceptional
challenges, every round polynomial with `q(0) + q(1) = σ` leaves at most `2 L + exc` escaping
challenges, `L` the list of `Q`. -/
theorem card_foldEscW_le {σ : E} {exc : ℕ}
    (hfold : FoldExact dom (d + 1) A (fun u ↦ Q (Fin.cons false u)) (fun u ↦ Q (Fin.cons true u))
      exc)
    (hW : ∀ c, IsMultiaffine (m + 1) fun r ↦ Wt r c) (hv : TViolW κ dom Q Wt σ A d)
    {quad : List E} (hq : QuadOK quad σ) :
    (foldEscW κ dom Q Wt A d quad).card ≤ 2 * (tlist dom Q A d).card + exc := by
  sorry

end Round

end
end LeanPcs
