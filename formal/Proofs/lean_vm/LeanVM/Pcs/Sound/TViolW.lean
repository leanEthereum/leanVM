module

public import LeanVM.Protocol.Whir.Sound.FoldRound
import LeanVM.Protocol.ToArkLib.Whir.Counting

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
    tclaim κ Φ U = tclaimW κ (fun r c ↦ Φ (r ++ bitsL c)) U :=
  rfl

/-- The claim is linear in the weight table. -/
theorem tclaimW_add {m κ : ℕ} (Wt Wt' : List E → (Fin κ → Bool) → E) (U : (Fin m → Bool) → E[X]) :
    tclaimW κ (fun r c ↦ Wt r c + Wt' r c) U = tclaimW κ Wt U + tclaimW κ Wt' U := by
  simp only [tclaimW, claimW, add_mul, Finset.sum_add_distrib]

/-- The claim is linear in the weight table. -/
theorem tclaimW_const_mul {m κ : ℕ} (a : E) (Wt : List E → (Fin κ → Bool) → E)
    (U : (Fin m → Bool) → E[X]) :
    tclaimW κ (fun r c ↦ a * Wt r c) U = a * tclaimW κ Wt U := by
  simp only [tclaimW, claimW, Finset.mul_sum, mul_assoc]

/-- The claim is linear in the tuple. -/
theorem tclaimW_add_C_mul {m κ : ℕ} (Wt : List E → (Fin κ → Bool) → E)
    (G U : (Fin m → Bool) → E[X]) (s : E) :
    tclaimW κ Wt (fun u ↦ G u + C s * U u) = tclaimW κ Wt G + s * tclaimW κ Wt U := by
  have h (u : Fin m → Bool) : lowMsg κ (G u + C s * U u) = lowMsg κ (G u) + s • lowMsg κ (U u) := by
    rw [← smul_eq_C_mul, map_add, map_smul]
  simp only [tclaimW, claimW, h, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The claim of a sum of weight tables is the sum of their claims. -/
theorem tclaimW_sum {m κ : ℕ} {ι : Type*} (s : Finset ι) (Ws : ι → List E → (Fin κ → Bool) → E)
    (U : (Fin m → Bool) → E[X]) :
    tclaimW κ (fun r c ↦ ∑ i ∈ s, Ws i r c) U = ∑ i ∈ s, tclaimW κ (Ws i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tclaimW, claimW]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [← ih]
    exact tclaimW_add (Ws a) (fun r c ↦ ∑ i ∈ s, Ws i r c) U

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
  simp only [honestW, claimW, foldRows, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have h := (hW c).head (bitsL u) (by simp) s
  rw [h]
  ring

/-- The honest polynomial sums to the claim. -/
theorem honestW_sum (hW : ∀ c, IsMultiaffine (m + 1) fun r ↦ Wt r c) :
    honestW Wt g 0 + (honestW Wt g 0 + 1 * (honestW Wt g 1 + 1 * honestW Wt g 2)) =
      claimW Wt g := by
  rw [honestW_eval Wt g hW 1]
  simp only [honestW, claimW, Matrix.cons_val_zero, foldRows, sum_cube_succ, bitsL_cons,
    bitE_false, bitE_true, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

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
  have hne : ![c₀, c₁, c₂] ≠ honestW Wt g := by
    intro heq
    apply hviol
    rw [← honestW_sum Wt g hW, ← hσ, polyEval_three, polyEval_three, ← heq]
    simp
  refine le_of_eq_of_le ?_ (card_quadratic_eq_le _ _ hne)
  refine congrArg Finset.card ?_
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, polyEval_three, ← honestW_eval Wt g hW]
  simp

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
  simp only [tclaimW]
  refine congrArg (claimW _) (funext fun u ↦ funext fun x ↦ ?_)
  simp only [foldRows, msgsT, joinT_false, joinT_true]
  have h : (1 - C α) * F u + C α * G u = (1 - α) • F u + α • G u := by
    simp only [smul_eq_C_mul, map_sub, map_one]
  rw [h, map_add, map_smul, map_smul]
  rfl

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
  obtain ⟨c₀, c₁, c₂, rfl, hσ⟩ := hq
  obtain ⟨ex, hex, hgood⟩ := hfold
  have hB₁ : (univ.filter fun α ↦ ∃ T ∈ tlist dom Q A d, polyEval [c₀, c₁, c₂] α =
      claimW (fun r ↦ Wt (α :: r)) (foldRows α (msgsT κ T))).card ≤
        2 * (tlist dom Q A d).card := by
    refine (card_filter_exists_le _ _ (N := 2) fun T hT ↦ ?_).trans (by rw [mul_comm])
    obtain ⟨hd, hag⟩ := (mem_tlist _ _ _ _ _).mp hT
    exact card_sumcheckW_bad_le Wt hW (msgsT κ T) σ c₀ c₁ c₂ hσ (hv T hd hag)
  refine (card_le_card fun α hα ↦ ?_).trans ((card_union_le _ _).trans (Nat.add_le_add hB₁ hex))
  rw [mem_union]
  by_cases hαex : α ∈ ex
  · exact Or.inr hαex
  refine Or.inl ?_
  simp only [foldEscW, TViolW, mem_filter, mem_univ, true_and, not_forall, not_not] at hα ⊢
  obtain ⟨U, hU, hag, hc⟩ := hα
  obtain ⟨P₀, P₁, hP₀, hP₁, hUeq, hS⟩ := hgood α hαex U _ hag
    (fun u ↦ by exact_mod_cast degree_lt_of_natDegree_le (hU u))
    (fun u x hx ↦ ((mem_agreeT _ _ _ _).mp hx) u)
  have hd₀ : DegLE d P₀ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₀ u); omega
  have hd₁ : DegLE d P₁ := fun u ↦ by have := natDegree_le_of_degree_lt (hP₁ u); omega
  have hsub : agreeT dom U (foldQ α Q) ⊆ agreeT dom (joinT P₀ P₁) Q := fun x hx ↦ by
    rw [agreeT_joinT, Finset.mem_inter, mem_agreeT, mem_agreeT]
    exact ⟨fun u ↦ (hS u x hx).1, fun u ↦ (hS u x hx).2⟩
  refine ⟨joinT P₀ P₁, (mem_tlist _ _ _ _ _).mpr ⟨degLE_joinT hd₀ hd₁,
    hag.trans (card_le_card hsub)⟩, ?_⟩
  rw [← tclaimW_fold, ← hc]
  exact congrArg _ (funext fun u ↦ hUeq u)

end Round

end
end LeanPcs
