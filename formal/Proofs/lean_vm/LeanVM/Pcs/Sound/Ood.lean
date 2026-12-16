module

public import LeanVM.Protocol.Whir.Sound.Sumcheck
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The out-of-domain step with the pad

ZOOK (ePrint 2026/391) Lemma 9.4, for leanPCS's code switch: the next level's message is
`(F, pad)`, `F` on `μ` cell bits and the pad `r_ood` of `p` cells, and the verifier samples the
point `o` and the pad weights `β` together, then reads `Σ_e eq(o, e) F_e + ⟨β, pad⟩`
(`oodPadValue`). As a polynomial in `(o, β)` it has total degree at most `max μ 1`, and two
distinct messages give distinct polynomials, so by Schwartz-Zippel they agree at at most
`max μ 1 · |E|^(μ + p - 1)` of the `|E|^(μ + p)` samples (`card_oodPad_eq_le`). Over a list of
`L` members, at most `C(L, 2) max μ 1 |E|^(μ + p - 1)` samples let two members with distinct
messages agree (`card_oodPadEsc_le`): probability `C(L, 2) max μ 1 / |E|`.

`eqB o e` is the Lagrange weight `Π_b (e_b ? o_b : 1 - o_b)`; the verifier's `eqEval` at a cube
point is it (`eqEval_bitsL`).
-/

namespace LeanPcs

open LeanVM.Parameters LeanVM.Protocol.Whir.Sound Finset

@[expose] public section

/-- The Lagrange weight `eq(o, e) = Π_b (e_b ? o_b : 1 - o_b)` of the cube point `e`. -/
def eqB {μ : ℕ} (o : Fin μ → E) (e : Fin μ → Bool) : E :=
  ∏ b, if e b then o b else 1 - o b

/-- The out-of-domain value of `(F, pad)` at the point `o` with pad weights `β`:
`Σ_e eq(o, e) F_e + Σ_j β_j pad_j`. -/
def oodPadValue {μ p : ℕ} (F : (Fin μ → Bool) → E) (pad : Fin p → E) (o : Fin μ → E)
    (β : Fin p → E) : E :=
  ∑ e, eqB o e * F e + ∑ j, β j * pad j

/-- The value is linear in the message. -/
theorem oodPadValue_sub {μ p : ℕ} (F F' : (Fin μ → Bool) → E) (pad pad' : Fin p → E)
    (o : Fin μ → E) (β : Fin p → E) :
    oodPadValue F pad o β - oodPadValue F' pad' o β = oodPadValue (F - F') (pad - pad') o β := by
  simp only [oodPadValue, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- At a cube point, the Lagrange weight is the indicator. -/
theorem eqB_bitE {μ : ℕ} (e₀ e : Fin μ → Bool) :
    eqB (fun b ↦ bitE (e₀ b)) e = if e = e₀ then 1 else 0 := by
  split
  · subst e
    refine Finset.prod_eq_one fun b _ ↦ ?_
    cases h : e₀ b <;> simp [h]
  · obtain ⟨b, hb⟩ : ∃ b, e b ≠ e₀ b := by
      by_contra h
      push Not at h
      exact ‹¬e = e₀› (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    revert hb
    cases e b <;> cases h₀ : e₀ b <;> simp [h₀]

/-- The value as a polynomial in the joint sample: `(o, β)` indexed by `Fin μ ⊕ Fin p`. -/
private noncomputable def oodPadPoly {μ p : ℕ} (F : (Fin μ → Bool) → E) (pad : Fin p → E) :
    MvPolynomial (Fin μ ⊕ Fin p) E :=
  ∑ e, MvPolynomial.C (F e) * ∏ b, (if e b then MvPolynomial.X (Sum.inl b) else
      1 - MvPolynomial.X (Sum.inl b)) +
    ∑ j, MvPolynomial.C (pad j) * MvPolynomial.X (Sum.inr j)

private theorem eval_oodPadPoly {μ p : ℕ} (F : (Fin μ → Bool) → E) (pad : Fin p → E)
    (x : Fin μ ⊕ Fin p → E) :
    MvPolynomial.eval x (oodPadPoly F pad) =
      oodPadValue F pad (fun b ↦ x (Sum.inl b)) (fun j ↦ x (Sum.inr j)) := by
  simp only [oodPadPoly, oodPadValue, eqB, map_add, map_sum, map_mul, map_prod,
    MvPolynomial.eval_C, MvPolynomial.eval_X,
    apply_ite (MvPolynomial.eval x), map_sub, map_one]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ ↦ mul_comm _ _)
    (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

private theorem totalDegree_oodPadPoly_le {μ p : ℕ} (F : (Fin μ → Bool) → E) (pad : Fin p → E) :
    (oodPadPoly F pad).totalDegree ≤ max μ 1 := by
  unfold oodPadPoly
  refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun e _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun b _ ↦ ?_).trans
      (b := ∑ _b : Fin μ, 1) (by simp))
    split
    · exact (MvPolynomial.totalDegree_X _).le
    · exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp) (MvPolynomial.totalDegree_X _).le)
  · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X]

/-- A nonzero message has a nonzero polynomial. -/
private theorem oodPadPoly_ne_zero {μ p : ℕ} {F : (Fin μ → Bool) → E} {pad : Fin p → E}
    (hne : (F, pad) ≠ 0) : oodPadPoly F pad ≠ 0 := by
  classical
  intro h0
  by_cases hF : F = 0
  · subst hF
    obtain ⟨j₀, hj₀⟩ : ∃ j, pad j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (Prod.ext rfl (funext hall))
    have := eval_oodPadPoly (μ := μ) 0 pad (Sum.elim 0 fun j ↦ if j = j₀ then 1 else 0)
    rw [h0, map_zero] at this
    simp [oodPadValue] at this
    exact hj₀ this.symm
  · obtain ⟨e₀, he₀⟩ : ∃ e, F e ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hF (funext hall)
    have := eval_oodPadPoly F pad (Sum.elim (fun b ↦ bitE (e₀ b)) 0)
    rw [h0, map_zero] at this
    simp [oodPadValue, eqB_bitE] at this
    exact he₀ this.symm

/-- **Schwartz-Zippel for the out-of-domain value with the pad.** Two distinct messages `(F, pad)`
and `(F', pad')` have equal values at at most `max μ 1 · |E|^(μ + p - 1)` samples `(o, β)`. -/
theorem card_oodPad_eq_le {μ p : ℕ} {F F' : (Fin μ → Bool) → E} {pad pad' : Fin p → E}
    (hne : (F, pad) ≠ (F', pad')) :
    (univ.filter fun ob : (Fin μ → E) × (Fin p → E) ↦
        oodPadValue F pad ob.1 ob.2 = oodPadValue F' pad' ob.1 ob.2).card ≤
      max μ 1 * Fintype.card E ^ (μ + p - 1) := by
  classical
  have hne0 : oodPadPoly (F - F') (pad - pad') ≠ 0 := oodPadPoly_ne_zero fun h ↦ hne <| by
    simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, sub_eq_zero] at h
    rw [h.1, h.2]
  calc
    _ ≤ (univ.filter fun x : Fin μ ⊕ Fin p → E ↦
          MvPolynomial.eval x (oodPadPoly (F - F') (pad - pad')) = 0).card := by
      refine Finset.card_le_card_of_injOn (fun ob ↦ Sum.elim ob.1 ob.2) (fun ob hob ↦ ?_)
        fun ob₁ _ ob₂ _ h ↦ ?_
      · simp only [coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hob ⊢
        rw [eval_oodPadPoly, ← oodPadValue_sub, sub_eq_zero]
        exact hob
      · exact (Equiv.sumArrowEquivProdArrow _ _ _).symm.injective h
    _ ≤ max μ 1 * Fintype.card E ^ (Fintype.card (Fin μ ⊕ Fin p) - 1) :=
      MvPolynomial.card_zeros_le_of_totalDegree_le _ hne0 (totalDegree_oodPadPoly_le _ _)
    _ = _ := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]

/-- **A collision over a list**: if any two distinct keys agree at at most `N` samples, at most
`C(|L|, 2) N` samples let two members of `L` with distinct keys agree. -/
theorem card_collision_le {X K Z Y : Type*} [Fintype Z] [DecidableEq Y] (L : Finset X)
    (key : X → K) (val : K → Z → Y) {N : ℕ}
    (h : ∀ k k', k ≠ k' → (univ.filter fun z ↦ val k z = val k' z).card ≤ N)
    [DecidablePred fun z ↦ ∃ U ∈ L, ∃ U' ∈ L, key U ≠ key U' ∧ val (key U) z = val (key U') z] :
    (univ.filter fun z ↦ ∃ U ∈ L, ∃ U' ∈ L, key U ≠ key U' ∧ val (key U) z = val (key U') z).card ≤
      L.card.choose 2 * N := by
  classical
  let bad : Finset K → Finset Z := fun P ↦
    univ.filter fun z ↦ ∀ k ∈ P, ∀ k' ∈ P, val k z = val k' z
  calc
    _ ≤ (((L.image key).powersetCard 2).biUnion bad).card := by
      refine Finset.card_le_card fun z hz ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨U, hU, U', hU', hne, heq⟩ := hz
      refine Finset.mem_biUnion.mpr ⟨{key U, key U'}, ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        exact ⟨Finset.insert_subset (mem_image_of_mem _ hU)
          (Finset.singleton_subset_iff.mpr (mem_image_of_mem _ hU')), Finset.card_pair hne⟩
      · simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rintro a (rfl | rfl) b (rfl | rfl) <;> simp [heq]
    _ ≤ ∑ P ∈ (L.image key).powersetCard 2, (bad P).card := Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ (L.image key).powersetCard 2, N := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      obtain ⟨k, k', hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
      refine (Finset.card_le_card fun z hz ↦ ?_).trans (h k k' hne)
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz k (by simp) k' (by simp)
    _ ≤ L.card.choose 2 * N := by
      rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 card_image_le)

open Classical in
/-- **The out-of-domain step with the pad** (ZOOK Lemma 9.4, count form). For a list `L` whose
members decode to next-level messages `dec U = (F, pad)`, at most
`C(|L|, 2) max μ 1 |E|^(μ + p - 1)` samples `(o, β)` let two members with distinct messages have
equal out-of-domain values. -/
theorem card_oodPadEsc_le {X : Type*} {μ p : ℕ} (L : Finset X)
    (dec : X → ((Fin μ → Bool) → E) × (Fin p → E)) :
    (univ.filter fun ob : (Fin μ → E) × (Fin p → E) ↦ ∃ U ∈ L, ∃ U' ∈ L, dec U ≠ dec U' ∧
        oodPadValue (dec U).1 (dec U).2 ob.1 ob.2 =
          oodPadValue (dec U').1 (dec U').2 ob.1 ob.2).card ≤
      L.card.choose 2 * (max μ 1 * Fintype.card E ^ (μ + p - 1)) := by
  have h := card_collision_le L dec
    (fun k (ob : (Fin μ → E) × (Fin p → E)) ↦ oodPadValue k.1 k.2 ob.1 ob.2)
    (N := max μ 1 * Fintype.card E ^ (μ + p - 1)) fun k k' hne ↦
      card_oodPad_eq_le (F := k.1) (pad := k.2) (F' := k'.1) (pad' := k'.2)
        (by simpa only [Prod.mk.eta] using hne)
  refine (Finset.card_le_card fun ob hob ↦ ?_).trans h
  rw [mem_filter] at hob ⊢
  exact hob

end
end LeanPcs
