module

public import LeanVM.Privacy.LeftRectangle
public import LeanVM.Privacy.RankBudget
import Mathlib.Data.Fintype.Powerset
import Mathlib.FieldTheory.Finiteness

/-!
# Counting masks by the number of active labels

For the public list of `doc/zk/recursion/certificate.md` all labels use sixteen
columns. Count low-rank masks by fixing the active labels and their coefficients.
Subtract one representative within each such class. Only earlier masks remain,
with separate rank thresholds on the left and on the whole input space.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {X C Y P L E : Type*} [AddCommGroup X] [Module 𝔽 X]
    [AddCommGroup Y] [Module 𝔽 Y] [AddCommGroup C] [Module 𝔽 C]
    [Fintype Y] [DecidableEq Y] [Fintype L] [DecidableEq L]
    {V : L → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module 𝔽 (V l)]
    [∀ l, Fintype (V l)] [∀ l, DecidableEq (V l)]
    {m : X →ₗ[𝔽] C} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y} {left : P → X}
    {e : (l : L) → V l →ₗ[𝔽] Y}

/-- The 376 columns limit each label to eleven field elements when the 200
linear readings and sixteen responses per retained coordinate have full rank. -/
theorem label_card_of_readout {W O : Type*} [Field E] [Finite E] [Module 𝔽 E]
    [AddCommGroup W] [Module E W] [Fintype W] [AddCommGroup O] [Module E O]
    (hE : finrank 𝔽 E = 192) (f : (Fin 376 → E) →ₗ[E] O)
    (hr : 200 + 16 * finrank E W ≤ finrank E (range f)) :
    Fintype.card W ≤ 2 ^ 2112 := by
  have hd : finrank E (range f) ≤ 376 := by
    simpa only [finrank_pi, Fintype.card_fin] using f.finrank_range_le
  have hw : finrank E W ≤ 11 := by omega
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := E),
    Module.natCard_eq_pow_finrank (K := 𝔽) (V := E), hE,
    Nat.card_eq_fintype_card (α := 𝔽), ZMod.card, show 2112 = 192 * 11 from rfl, pow_mul]
  exact Nat.pow_le_pow_right (by decide : 0 < 2 ^ 192) hw

omit [DecidableEq Y] [∀ l, DecidableEq (V l)] in
/-- Earlier outputs and twelve labels of at most eleven field elements each fit
the bit budget of the tail estimate whenever their images span the output. -/
theorem card_outputs_le {Z : Type*} [Fintype Z] (base : Z → Y)
    (label : (l : L) → V l →ₗ[𝔽] Y)
    (hspan : ∀ y, ∃ z : Z, ∃ v : (l : L) → V l, base z + ∑ l, label l (v l) = y)
    (hl : Fintype.card L = 12) (hz : Fintype.card Z ≤ 2 ^ (192 * 12 * (32 + 2 * 17)))
    (hv : ∀ l, Fintype.card (V l) ≤ 2 ^ 2112) : Fintype.card Y ≤ 2 ^ cutBits := by
  let f (p : Z × ((l : L) → V l)) := base p.1 + ∑ l, label l (p.2 l)
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z, v, h⟩ := hspan y
    exact ⟨(z, v), h⟩
  refine (Fintype.card_le_of_surjective f hs).trans ?_
  rw [Fintype.card_prod, Fintype.card_pi]
  have hp : (∏ l, Fintype.card (V l)) ≤ ∏ _ : L, 2 ^ 2112 :=
    Finset.prod_le_prod fun l _ ↦ hv l
  rw [Finset.prod_const, Finset.card_univ, hl] at hp
  refine (Nat.mul_le_mul hz hp).trans_eq ?_
  rw [← pow_mul, ← pow_add]
  exact congrArg (fun n : ℕ ↦ 2 ^ n) (by decide)

/-- Earlier masks at the two thresholds for removing a representative at support
size `s`. With no active label, omit zero to avoid charging a constant mask. -/
def earlierMasks (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (e : (l : L) → V l →ₗ[𝔽] Y) (left : P → X) (s u : ℕ) : Finset (Dual 𝔽 Y) :=
  (masks Y).filter fun t ↦ (∀ l, t.comp (e l) = 0) ∧ (s = 0 → t ≠ 0) ∧
    polarRank m B t ≤ 2 * u ∧ leftRank m B left t + 3072 * s ≤ 2 * u

/-- Pairwise differences obey both rank bounds. Keeping this property when a
representative is subtracted lets later stages take differences within their
own fibers without doubling the thresholds. -/
def EarlierFamily (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (e : (l : L) → V l →ₗ[𝔽] Y) (left : P → X) (s u : ℕ) (M : Finset (Dual 𝔽 Y)) : Prop :=
  M ⊆ earlierMasks m B e left s u ∧ ∀ t ∈ M, ∀ b ∈ M,
    polarRank m B (t - b) ≤ 2 * u ∧ leftRank m B left (t - b) + 3072 * s ≤ 2 * u

/-- Maximum size of an earlier mask family with the two difference bounds. -/
def earlierCapacity (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (e : (l : L) → V l →ₗ[𝔽] Y) (left : P → X) (s u : ℕ) : ℕ := by
  classical
  exact ((earlierMasks m B e left s u).powerset.filter
    (EarlierFamily m B e left s u)).sup Finset.card

omit [DecidableEq L] [∀ l, DecidableEq (V l)] in
/-- Bound the maximum by bounding each possible family. -/
theorem earlierCapacity_le {s u n : ℕ}
    (h : ∀ M, EarlierFamily m B e left s u M → M.card ≤ n) :
    earlierCapacity m B e left s u ≤ n := by
  classical
  unfold earlierCapacity
  exact Finset.sup_le fun M hM ↦ h M (Finset.mem_filter.mp hM).2

omit [DecidableEq L] [∀ l, DecidableEq (V l)] in
/-- Every pairwise admissible family contributes at most the maximum. -/
theorem EarlierFamily.card_le {s u : ℕ} {M : Finset (Dual 𝔽 Y)}
    (h : EarlierFamily m B e left s u M) :
    M.card ≤ earlierCapacity m B e left s u := by
  classical
  unfold earlierCapacity
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr h.1, h⟩)

variable [Finite X] [Field E] [Finite E] [Module 𝔽 E] [∀ l, Module E (V l)]
    {col : L → Fin 16 → E → P}

/-- If only the indicated labels are active, count their masks and then the earlier
masks of the projected differences. At support zero use the original masks. -/
theorem LeftRectangle.count_support (hr : LeftRectangle m B e left col)
    (hE : finrank 𝔽 E = 192) (hv : ∀ l, Fintype.card (V l) ≤ 2 ^ 2112)
    (S : Finset L) (u : ℕ) (M : Finset (Dual 𝔽 Y))
    (hm : ∀ t ∈ M, t ≠ 0 ∧ polarRank m B t ≤ u ∧ activeSet e t = S) :
    M.card ≤ 2 ^ (2112 * S.card) * earlierCapacity m B e left S.card u := by
  let A := (l : S) → ↥(masks (V l))
  let key (t : Dual 𝔽 Y) : A := fun l ↦ ⟨t.comp (e l), mem_masks _⟩
  have hz (t : Dual 𝔽 Y) (ht : t ∈ M) (l : L) (hl : l ∉ S) : t.comp (e l) = 0 := by
    by_contra h
    apply hl
    rw [← (hm t ht).2.2]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have hc : (M.image key).card ≤ 2 ^ (2112 * S.card) := by
    refine (Finset.card_le_univ _).trans ?_
    simp only [A, Fintype.card_pi, Fintype.card_coe, card_masks]
    have hp : (∏ l : S, Fintype.card (V l)) ≤ ∏ _ : S, 2 ^ 2112 :=
      Finset.prod_le_prod fun l _ ↦ hv l
    rwa [Finset.prod_const, Finset.card_univ, Fintype.card_coe, ← pow_mul] at hp
  rw [mul_comm]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hc)
  apply Finset.card_le_mul_card_image
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  let F := M.filter fun t ↦ key t = key b
  have hf {t} (ht : t ∈ F) : t ∈ M := (Finset.mem_filter.mp ht).1
  have he {t} (ht : t ∈ F) (l : L) : t.comp (e l) = b.comp (e l) := by
    by_cases hl : l ∈ S
    · exact congrArg (fun f : A ↦ (f ⟨l, hl⟩).val) (Finset.mem_filter.mp ht).2
    · rw [hz t (hf ht) l hl, hz b hb l hl]
  have hd (t) (ht : t ∈ F) (d) (hd : d ∈ F) :
      polarRank m B (t - d) ≤ 2 * u ∧ leftRank m B left (t - d) + 3072 * S.card ≤ 2 * u := by
    have h₂ : polarRank m B t + polarRank m B d ≤ 2 * u := by
      rw [two_mul]
      exact Nat.add_le_add (hm t (hf ht)).2.1 (hm d (hf hd)).2.1
    have hleft := (hr.difference hE (fun l ↦ (he ht l).trans (he hd l).symm)).trans h₂
    rw [← activeSet_card, (hm t (hf ht)).2.2] at hleft
    exact ⟨(polarRank_sub_le t d).trans h₂, hleft⟩
  by_cases hs : S.card = 0
  · refine EarlierFamily.card_le (M := F) ⟨?_, hd⟩
    intro t ht
    obtain ⟨hn, hv', _⟩ := hm t (hf ht)
    have he₀ : S = ∅ := Finset.card_eq_zero.mp hs
    have hu := (leftRank_le (left := left) (m := m) (B := B) t).trans hv'
    exact Finset.mem_filter.mpr ⟨mem_masks _, fun l ↦ hz t (hf ht) l (by simp [he₀]),
      fun _ ↦ hn, by omega, by omega⟩
  let G := F.image (fun t ↦ t - b)
  have hcard : G.card = F.card :=
    Finset.card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)
  refine hcard.ge.trans (EarlierFamily.card_le (M := G) ⟨?_, ?_⟩)
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨mem_masks _, fun l ↦ by rw [sub_comp, he ha, sub_self],
      fun h ↦ (hs h).elim, hd a ha b (Finset.mem_filter.mpr ⟨hb, rfl⟩)⟩
  intro t ht d hd'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd'
  rw [sub_sub_sub_cancel_right]
  exact hd a ha c hc

/-- Only supports with `3072 * s ≤ u` contribute. For each such size, pay for
the choice of labels, their coefficients and the earlier masks, in that order. -/
theorem LeftRectangle.count_le (hr : LeftRectangle m B e left col)
    (hE : finrank 𝔽 E = 192) (hl : Fintype.card L = 12)
    (hv : ∀ l, Fintype.card (V l) ≤ 2 ^ 2112) (u : ℕ) :
    (((masks Y).erase 0).filter fun t ↦ polarRank m B t ≤ u).card ≤
      ∑ s ∈ Finset.range 13 with 3072 * s ≤ u, Nat.choose 12 s * 2 ^ (2112 * s) *
        earlierCapacity m B e left s u := by
  let T := ((masks Y).erase 0).filter fun t ↦ polarRank m B t ≤ u
  have hs (t) (ht : t ∈ T) :
      activeCount e t ∈ (Finset.range 13).filter fun s ↦ 3072 * s ≤ u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      (rank_sixteen hr.selected hE t).trans (Finset.mem_filter.mp ht).2⟩
    rw [← activeSet_card]
    exact (Finset.card_le_univ _).trans_lt (by rw [hl]; decide)
  rw [Finset.card_eq_sum_card_fiberwise hs]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  let M := T.filter fun t ↦ activeCount e t = s
  have hp (t) (ht : t ∈ M) : activeSet e t ∈ Finset.univ.powersetCard s := by
    rw [Finset.mem_powersetCard_univ, activeSet_card]
    exact (Finset.mem_filter.mp ht).2
  rw [Finset.card_eq_sum_card_fiberwise hp]
  have hcard : (Finset.univ (α := L) |>.powersetCard s).card = Nat.choose 12 s := by
    rw [Finset.card_powersetCard, Finset.card_univ, hl]
  rw [← hcard, mul_assoc, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  have hc := Finset.mem_powersetCard_univ.mp hS
  rw [← hc]
  refine hr.count_support hE hv S u _ ?_
  intro t ht
  obtain ⟨ht', hset⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht'', hrank⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht').1
  exact ⟨(Finset.mem_erase.mp ht'').1, hrank, hset⟩

end

end LeanVM.Privacy
