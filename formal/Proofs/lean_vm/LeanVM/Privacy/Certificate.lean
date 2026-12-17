module

public import LeanVM.Privacy.MaskCount
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A single disclosure for all the quadratic outputs

The public 376-pair test in `doc/zk/recursion/certificate.md` has sixteen responses
for every active label. This specialization of the shared row count in
`doc/zk/recursion/cut.md` needs no subdivision of the disclosure. The expected
counts for earlier masks remain a premise, as does realization of the public rows
on the switch space.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {X C Y P L E Ω : Type*} [AddCommGroup X] [Module 𝔽 X]
    [AddCommGroup Y] [Module 𝔽 Y] [AddCommGroup C] [Module 𝔽 C]
    [Fintype Y] [DecidableEq Y] [Fintype L] [Fintype Ω]
    {V : L → Type*} [∀ l, AddCommGroup (V l)] [∀ l, Module 𝔽 (V l)]
    [∀ l, Fintype (V l)]
    {m : Ω → X →ₗ[𝔽] C} {B : Ω → X →ₗ[𝔽] X →ₗ[𝔽] Y} {left : Ω → P → X}
    {e : Ω → (l : L) → V l →ₗ[𝔽] Y} {p : Law Ω} {good : Ω → Prop} [DecidablePred good]

/-- Residual count needed from the earlier outputs. With `s` active labels and
`u = v + 1536 * s`, bound the expected maximum family size at full rank at most `2 * u` and
left rank at most `2 * v`. The support price includes `2112 - 1536 = 576` bits per
label. The expectation is taken before conditioning on the good event. -/
def EarlierCountBound (p : Law Ω) (good : Ω → Prop) [DecidablePred good]
    (m : Ω → X →ₗ[𝔽] C) (B : Ω → X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (e : Ω → (l : L) → V l →ₗ[𝔽] Y) (left : Ω → P → X) : Prop :=
  ∀ s ≤ 12, ∀ v : ℕ, 1536 * s ≤ v → v + 1536 * s ≤ cutBits + 450 →
    (Nat.choose 12 s : ℝ) * 2 ^ (576 * s) *
      mean p (fun w ↦ if good w then
        (earlierCapacity (m w) (B w) (e w) (left w) s (v + 1536 * s) : ℝ) else 0) ≤
      classMargin * 2 ^ v

/-- Restore the shift in the rank threshold and the full cost of the labels. -/
theorem EarlierCountBound.unshift (hc : EarlierCountBound p good m B e left)
    {s u : ℕ} (hs : s ≤ 12) (hu : u ≤ cutBits + 450) (hr : 3072 * s ≤ u) :
    (Nat.choose 12 s : ℝ) * 2 ^ (2112 * s) *
      mean p (fun w ↦ if good w then
        (earlierCapacity (m w) (B w) (e w) (left w) s u : ℝ) else 0) ≤
      classMargin * 2 ^ u := by
  let v := u - 1536 * s
  have hv : v + 1536 * s = u := by unfold v; omega
  have h := hc s hs v (by unfold v; omega) (by rwa [hv])
  rw [hv] at h
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (2 : ℝ) ^ (1536 * s))).trans_eq ?_)
  · rw [show 2112 * s = 576 * s + 1536 * s by omega, pow_add]
    exact le_of_eq (by ac_rfl)
  · rw [mul_assoc, ← pow_add, hv]

variable [DecidableEq L] [∀ l, DecidableEq (V l)]
    [Fintype X] [Field E] [Finite E] [Module 𝔽 E] [∀ l, Module E (V l)]
    {col : Ω → L → Fin 16 → E → P}

/-- Count all low-rank masks under one disclosure. Of the 91 classes allowed by
the cut bound, at most thirteen are needed for the 376-pair variant. -/
theorem EarlierCountBound.count (hc : EarlierCountBound p good m B e left)
    (hE : finrank 𝔽 E = 192) (hl : Fintype.card L = 12)
    (hv : ∀ w, good w → ∀ l, Fintype.card (V l) ≤ 2 ^ 2112)
    (hr : ∀ w, good w → LeftRectangle (m w) (B w) (e w) (left w) (col w))
    (u : ℕ) (hu : u ≤ cutBits + 450) :
    mean p (fun w ↦ (((if good w then (masks Y).erase 0 else ∅).filter
      fun t ↦ polarRank (m w) (B w) t ≤ u).card : ℝ)) ≤ cutMargin * 2 ^ u := by
  let S := (Finset.range 13).filter fun s ↦ 3072 * s ≤ u
  let price (s : ℕ) : ℝ := (Nat.choose 12 s : ℝ) * 2 ^ (2112 * s)
  let D (w : Ω) (s : ℕ) := if good w then
    (earlierCapacity (m w) (B w) (e w) (left w) s u : ℝ) else 0
  have h (w : Ω) : (((if good w then (masks Y).erase 0 else ∅).filter
      fun t ↦ polarRank (m w) (B w) t ≤ u).card : ℝ) ≤ ∑ s ∈ S, price s * D w s := by
    by_cases hw : good w
    · simp only [D, price, ite_eq_left hw]
      exact_mod_cast (hr w hw).count_le hE hl (hv w hw) u
    · simp [D, hw]
  have hb (s : ℕ) (hs : s ∈ S) :
      ∑ w, p.mass w * (price s * D w s) ≤ classMargin * 2 ^ u := by
    obtain ⟨hs', hu'⟩ := Finset.mem_filter.mp hs
    simp only [mul_left_comm (p.mass _) (price s), ← Finset.mul_sum]
    exact hc.unshift (Nat.le_of_lt_succ (Finset.mem_range.mp hs')) hu hu'
  unfold mean
  refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h w) (p.nonneg w)).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, cutMargin, mul_assoc]
  have hn : (S.card : ℝ) ≤ 91 := by
    have h₁ : S.card ≤ 91 :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_range]; decide)
    exact_mod_cast h₁
  exact mul_le_mul_of_nonneg_right hn (by unfold classMargin; positivity)

/-- The residual earlier mask counts, output budget and shared rectangle imply a
single expected inverse rank sum for all quadratic outputs together. -/
theorem EarlierCountBound.energy (hc : EarlierCountBound p good m B e left)
    (hE : finrank 𝔽 E = 192) (hl : Fintype.card L = 12)
    (hv : ∀ w, good w → ∀ l, Fintype.card (V l) ≤ 2 ^ 2112)
    (hy : ∀ w, good w → Fintype.card Y ≤ 2 ^ cutBits)
    (hr : ∀ w, good w → LeftRectangle (m w) (B w) (e w) (left w) (col w)) :
    mean p (fun w ↦ if good w then
      ∑ t ∈ (masks Y).erase 0, ((2 : ℝ) ^ polarRank (m w) (B w) t)⁻¹
      else 0) < ((2 : ℝ) ^ 360)⁻¹ := by
  let T (w : Ω) := if good w then (masks Y).erase 0 else ∅
  have ht (w : Ω) : (T w).card ≤ 2 ^ cutBits := by
    by_cases hw : good w
    · rw [show T w = (masks Y).erase 0 from ite_eq_left hw]
      exact Finset.card_erase_le.trans (card_masks.le.trans (hy w hw))
    · simp [T, hw]
  refine lt_of_eq_of_lt ?_ (cut_rank_sum p T (fun w ↦ polarRank (m w) (B w)) ht
    (hc.count hE hl hv hr))
  congr 1
  funext w
  by_cases hw : good w <;> simp [T, hw]

/-- Single-disclosure comparison for the 376-pair certificate. The public readout
must have rank `200 + 16 * dim V` on each good draw at each label. The joint
realization hypothesis `hj` lifts the local kernels while erasing earlier outputs on
the entire left projection. The assumption `hc` concerns only earlier masks.
The resulting mean distance includes the probability of the good event. -/
theorem tv_certificate_376 [Fintype C] [DecidableEq C]
    {O : L → Type*} [∀ l, AddCommGroup (O l)] [∀ l, Module E (O l)] {Z : Type*} [Fintype Z]
    (hE : finrank 𝔽 E = 192) (hl : Fintype.card L = 12)
    (q : Ω → X → Y) (hq : ∀ w, good w → IsPolar (q w) (B w))
    (base : Ω → Z → Y) (hz : Fintype.card Z ≤ 2 ^ (192 * 12 * (32 + 2 * 17)))
    (hspan : ∀ w, good w → ∀ a, ∃ z : Z, ∃ v : (l : L) → V l,
      base w z + ∑ l, e w l (v l) = a)
    (y : Ω → L → (Fin 376 → E) →ₗ[E] (Fin 200 → E))
    (b : Ω → (l : L) → (Fin 376 → E) →ₗ[E] (Fin 16 → V l))
    (read : Ω → (l : L) → (Fin 200 → E) × (Fin 16 → V l) →ₗ[E] O l)
    (hr : ∀ w, good w → ∀ l, 200 + 16 * finrank E (V l) ≤
      finrank E (range ((read w l).comp ((y w l).prod (b w l)))))
    (hj : ∀ w, good w → ∀ d : L → Fin 376 → E, (∀ l, y w l (d l) = 0) →
      ∃ h : ker (m w),
        (∀ l i z, B w h (left w (col w l i z)) = e w l (z • b w l (d l) i)) ∧
        (∀ a, ∃ v : (l : L) → V l, B w h (left w a) = ∑ l, e w l (v l)))
    (hc : EarlierCountBound p good m B e left) :
    mean p (fun w ↦ if good w then tv (sample (fun x ↦ (m w x, q w x)))
      (joint (sample (m w)) (fun _ ↦ uniform Y)) else 0) ≤ ((2 : ℝ) ^ 181)⁻¹ := by
  have hv (w : Ω) (hw : good w) (l : L) : Fintype.card (V l) ≤ 2 ^ 2112 :=
    label_card_of_readout hE _ (hr w hw l)
  have hy (w : Ω) (hw : good w) : Fintype.card Y ≤ 2 ^ cutBits :=
    card_outputs_le (base w) (e w) (hspan w hw) hl hz (hv w hw)
  have hrect (w : Ω) (hw : good w) :
      LeftRectangle (m w) (B w) (e w) (left w) (col w) :=
    rectangle_of_readout (y w) (b w) (read w) (hr w hw) (hj w hw)
  exact mean_tv_fourier p good m q B hq (hc.energy hE hl hv hy hrect).le

end

end LeanVM.Privacy
