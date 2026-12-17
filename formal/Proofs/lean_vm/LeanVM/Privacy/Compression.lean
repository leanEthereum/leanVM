module

public import LeanVM.Privacy.Fourier
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# A separate linear disclosure for each group of masks

Use the subset comparison of `doc/zk/recursion/compression.md`. On a fixed tape,
partition the nonconstant output characters. Each group can use a different linear
disclosure and extra quadratic outputs, provided they reconstruct the same retained
data. The extra outputs cost masks only within their group.
-/

@[expose] public section

namespace LeanVM.Privacy

open LinearMap Module

noncomputable section

local notation "𝔽" => ZMod 2

variable {X C D Y U : Type*} [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y]

/-- A real test's Fourier coefficient under uniform measure. -/
def walshCoeff (f : Y → ℝ) (t : Dual 𝔽 Y) : ℝ :=
  (Fintype.card Y : ℝ)⁻¹ * ∑ y, walsh t y * f y

variable [DecidableEq Y]

/-- Summing all characters with their coefficients recovers the test. -/
theorem walsh_inversion (f : Y → ℝ) (a : Y) :
    ∑ t ∈ masks Y, walsh t a * walshCoeff f t = f a := by
  have hn : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = (Fintype.card Y : ℝ)⁻¹ *
        ∑ t ∈ masks Y, ∑ y, walsh t a * walsh t y * f y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [walshCoeff, mul_left_comm]
      simp only [Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, walsh_orthogonal, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Parseval's identity with normalization by the number of outcomes. -/
theorem walsh_parseval (f : Y → ℝ) :
    ∑ t ∈ masks Y, walshCoeff f t ^ 2 = mean (uniform Y) (fun y ↦ f y ^ 2) := by
  calc
    _ = ∑ t ∈ masks Y, ∑ y, (Fintype.card Y : ℝ)⁻¹ * f y * (walsh t y * walshCoeff f t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [sq]
      conv_lhs => lhs; rw [walshCoeff]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, walsh_inversion, mean, uniform, mul_assoc, sq]

/-- A test bounded by one has at most unit energy on any group of masks. -/
private theorem walsh_energy (S : Finset (Dual 𝔽 Y)) {f : Y → ℝ} (hf : ∀ y, f y ^ 2 ≤ 1) :
    ∑ t ∈ S, walshCoeff f t ^ 2 ≤ 1 := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (show S ⊆ masks Y from fun t _ ↦ mem_masks t)
    (fun _ _ _ ↦ sq_nonneg _)).trans ?_
  rw [walsh_parseval]
  exact (mean_bounds _ (fun y ↦ ⟨sq_nonneg (f y), hf y⟩)).2

/-- Contribution to an expected test from one group of output masks. -/
def maskTerm {R : Type*} [Fintype R] [Nonempty R] (d : R → D) (q : R → Y)
    (S : Finset (Dual 𝔽 Y)) (f : D → Y → ℝ) : ℝ :=
  mean (uniform R) fun x ↦ ∑ t ∈ S, walsh t (q x) * walshCoeff (f (d x)) t

section Blocks

/-- Squaring each fiber sum and summing the squares counts pairs in the same fiber. -/
private theorem fiber_square {R A : Type*} [Fintype R] [Fintype A] [DecidableEq A]
    (d : R → A) (g : R → ℝ) :
    (∑ a, (∑ x, if d x = a then g x else 0) ^ 2) =
      ∑ x, ∑ y, if d x = d y then g x * g y else 0 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp [mul_ite, eq_comm, mul_comm]

variable [AddCommGroup X] [Module 𝔽 X] [Fintype X]
    [AddCommGroup C] [Module 𝔽 C] [DecidableEq C]
    (m : X →ₗ[𝔽] C) {q : X → Y} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y}

/-- The unconditioned signed mass on one disclosure fiber and one mask. -/
private def fiberCoeff (q : X → Y) (c : range m) (t : Dual 𝔽 Y) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ *
    ∑ x, if m.rangeRestrict x = c then walsh t (q x) else 0

omit [Fintype Y] [DecidableEq Y] in
/-- Equal disclosures restrict only the shift in the polar sum. -/
private theorem fiber_energy [Fintype (range m)] (hq : IsPolar q B) (t : Dual 𝔽 Y) :
    (Fintype.card (range m) : ℝ) * ∑ c, fiberCoeff m q c t ^ 2 ≤
      ((2 : ℝ) ^ polarRank m B t)⁻¹ := by
  have hm (x h : X) : m x = m (x + h) ↔ m h = m 0 := by
    rw [map_add, map_zero, eq_comm, add_eq_left]
  have he (x y : X) : m.rangeRestrict x = m.rangeRestrict y ↔ m x = m y :=
    Subtype.val_inj.symm
  rw [← hq.inverse_rank m t, Nat.card_eq_fintype_card]
  simp only [fiberCoeff, mul_pow, ← Finset.mul_sum, fiber_square, he]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (polar_sum m hm (hq.quadratic t)) (sq_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_mul_inv, ← mul_assoc _ (Fintype.card X : ℝ), sq, mul_assoc _ _
    (Fintype.card X : ℝ), inv_mul_cancel₀ hn, mul_one, mul_assoc]

omit [DecidableEq Y] in
/-- Grouping a test by its disclosure fibers gives an inner product. -/
private theorem maskTerm_fibers [Fintype (range m)] (q : X → Y) (S : Finset (Dual 𝔽 Y))
    (f : C → Y → ℝ) :
    maskTerm m q S f = ∑ z ∈ (Finset.univ (α := range m)) ×ˢ S,
      fiberCoeff m q z.1 z.2 * walshCoeff (f z.1.val) z.2 := by
  rw [maskTerm, mean, ← Finset.sum_fiberwise Finset.univ m.rangeRestrict, Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [fiberCoeff, ← Finset.sum_filter, Finset.mul_sum, Finset.sum_mul, uniform]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun x hx ↦ ?_
  have he : m x = c.val := congrArg Subtype.val (Finset.mem_filter.mp hx).2
  rw [he, mul_assoc]

omit [DecidableEq C] in
/-- The squared contribution of any set of masks to a test bounded by one costs
only the sum of their reciprocal polar image sizes. -/
theorem maskTerm_sq (hq : IsPolar q B) (S : Finset (Dual 𝔽 Y)) {f : C → Y → ℝ}
    (hf : ∀ c y, f c y ^ 2 ≤ 1) :
    maskTerm m q S f ^ 2 ≤ ∑ t ∈ S, ((2 : ℝ) ^ polarRank m B t)⁻¹ := by
  classical
  let := Fintype.ofSurjective m.rangeRestrict (range_eq_top.mp m.range_rangeRestrict)
  let P := (Finset.univ (α := range m)) ×ˢ S
  let a (z : range m × Dual 𝔽 Y) := fiberCoeff m q z.1 z.2
  let b (z : range m × Dual 𝔽 Y) := walshCoeff (f z.1.val) z.2
  have hb : ∑ z ∈ P, b z ^ 2 ≤ (Fintype.card (range m) : ℝ) := by
    rw [Finset.sum_product]
    calc
      _ ≤ ∑ _ : range m, (1 : ℝ) := Finset.sum_le_sum fun c _ ↦
        walsh_energy S (f := f c.val) (hf c.val)
      _ = _ := by simp
  rw [maskTerm_fibers]
  refine (Finset.sum_mul_sq_le_sq_mul_sq P a b).trans ?_
  refine (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans ?_
  rw [mul_comm, Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦ fiber_energy m hq t

end Blocks

variable [AddCommGroup U] [Module 𝔽 U] [Fintype U] [DecidableEq U]

omit [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] in
/-- The character on a pair is the product of the two component characters. -/
theorem walsh_coprod (t : Dual 𝔽 Y) (s : Dual 𝔽 U) (y : Y) (u : U) :
    walsh (t.coprod s) (y, u) = walsh t y * walsh s u :=
  bitSign_add _ _

omit [DecidableEq Y] [DecidableEq U] in
/-- Computing the Fourier coefficient of a test on a pair takes one transform
in each variable. -/
private theorem walshCoeff_coprod (f : Y × U → ℝ) (t : Dual 𝔽 Y) (s : Dual 𝔽 U) :
    walshCoeff f (t.coprod s) =
      walshCoeff (fun u ↦ walshCoeff (fun y ↦ f (y, u)) t) s := by
  simp only [walshCoeff, Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type]
  rw [Finset.sum_comm, mul_assoc, Finset.mul_sum _ _ (Fintype.card Y : ℝ)⁻¹]
  refine congrArg ((Fintype.card U : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [mul_left_comm (walsh s u)]
  simp only [walsh_coprod, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- A pair of masks names one distinct joint mask. -/
private def pairMask : (Dual 𝔽 Y × Dual 𝔽 U) ↪ Dual 𝔽 (Y × U) where
  toFun p := p.1.coprod p.2
  inj' := by
    intro a b he
    refine Prod.ext (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun u ↦ ?_)
    · simpa only [coprod_apply, map_zero, add_zero] using DFunLike.congr_fun he (y, 0)
    · simpa only [coprod_apply, map_zero, zero_add] using DFunLike.congr_fun he (0, u)

omit [Fintype Y] [DecidableEq Y] [Fintype U] [DecidableEq U] in
/-- Each component acts only on its own coordinate. -/
private theorem pairMask_apply (t : Dual 𝔽 Y) (s : Dual 𝔽 U) :
    pairMask (t, s) = t.coprod s := rfl

omit [DecidableEq Y] in
/-- If the extra coordinates and linear disclosure determine the retained data,
sum over all extra masks to recover this group's original contribution. -/
private theorem maskTerm_refine {R A : Type*} [Fintype R] [Nonempty R]
    (d : R → D) (q : R → Y) (m : R → A) (v : R → U)
    (read : A → U → D) (hr : ∀ x, read (m x) (v x) = d x)
    (S : Finset (Dual 𝔽 Y)) (f : D → Y → ℝ) :
    maskTerm d q S f = maskTerm m (fun x ↦ (q x, v x)) ((S ×ˢ masks U).map pairMask)
      (fun c z ↦ f (read c z.2) z.1) := by
  unfold maskTerm
  refine congrArg (mean (uniform R)) (funext fun x ↦ ?_)
  rw [Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [pairMask_apply, walsh_coprod, walshCoeff_coprod,
    mul_assoc, ← Finset.mul_sum, walsh_inversion, hr]

/-- A group may reconstruct retained data from its own linear disclosure
and additional quadratic measurements. Only these additional masks enter its cost. -/
theorem maskTerm_le [AddCommGroup X] [Module 𝔽 X] [Fintype X]
    [AddCommGroup C] [Module 𝔽 C] (d : X → D) (q : X → Y)
    (m : X →ₗ[𝔽] C) (v : X → U) (read : C → U → D) (hr : ∀ x, read (m x) (v x) = d x)
    {B : X →ₗ[𝔽] X →ₗ[𝔽] Y × U} (hq : IsPolar (fun x ↦ (q x, v x)) B)
    (S : Finset (Dual 𝔽 Y)) {f : D → Y → ℝ} (hf : ∀ a y, f a y ^ 2 ≤ 1) :
    maskTerm d q S f ≤ Real.sqrt (∑ t ∈ S, ∑ s ∈ masks U,
      ((2 : ℝ) ^ polarRank m B (t.coprod s))⁻¹) := by
  apply Real.le_sqrt_of_sq_le
  rw [maskTerm_refine d q m v read hr]
  refine (maskTerm_sq m hq _ (fun c z ↦ hf (read c z.2) z.1)).trans_eq ?_
  rw [Finset.sum_map, Finset.sum_product]
  simp only [pairMask_apply]

section Partition

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq Y] in
/-- Grouping the terms by any function of the mask preserves the sum. -/
private theorem maskTerm_partition {R : Type*} [Fintype R] [Nonempty R] (d : R → D)
    (q : R → Y) (S : Finset (Dual 𝔽 Y)) (f : D → Y → ℝ) (group : Dual 𝔽 Y → J) :
    maskTerm d q S f = ∑ j, maskTerm d q (S.filter fun t ↦ group t = j) f := by
  simp only [maskTerm, mean, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.sum_fiberwise S group _).symm

/-- The constant mask gives exactly the mean over independent uniform outputs. -/
private theorem maskTerm_erase {R : Type*} [Fintype R] [Nonempty R] [Fintype D]
    [DecidableEq D] (d : R → D) (q : R → Y) (f : D → Y → ℝ) :
    maskTerm d q ((masks Y).erase 0) f =
      mean (sample (fun x ↦ (d x, q x))) (fun z ↦ f z.1 z.2) -
      mean (joint (sample d) (fun _ ↦ uniform Y)) (fun z ↦ f z.1 z.2) := by
  have hz (y : Y) : walsh 0 y = 1 := by simp [walsh, bitSign]
  have hzero (g : Y → ℝ) : walshCoeff g 0 = mean (uniform Y) g := by
    simp only [walshCoeff, hz, one_mul, mean, uniform, Finset.mul_sum]
  rw [maskTerm, mean_sample, mean_joint_sample]
  simp only [Finset.sum_erase_eq_sub (mem_masks _), walsh_inversion, hzero, hz, one_mul,
    mean, mul_sub, Finset.sum_sub_distrib]

/-- Scaling a binary test to values in the symmetric interval doubles its advantage. -/
private theorem mean_scale {A : Type*} [Fintype A] (p : Law A) (g : A → ℝ) :
    mean p (fun a ↦ 2 * g a - 1) = 2 * mean p g - 1 := by
  simp only [mean, mul_sub, mul_one, Finset.sum_sub_distrib, p.total, Finset.mul_sum,
    mul_left_comm]

/-- Partition the nonconstant masks by any index, such as the set of active labels.
For each group reconstruct the retained data from a linear measurement and extra
quadratic outputs. The distance to refreshing the other measurements is at most half
the sum of the square roots of the groups' inverse rank sums. -/
theorem tv_compression [AddCommGroup X] [Module 𝔽 X] [Fintype X] [Fintype D] [DecidableEq D]
    {A V : J → Type*} [∀ j, AddCommGroup (A j)] [∀ j, Module 𝔽 (A j)]
    [∀ j, AddCommGroup (V j)] [∀ j, Module 𝔽 (V j)] [∀ j, Fintype (V j)]
    [∀ j, DecidableEq (V j)] (d : X → D) (q : X → Y) (group : Dual 𝔽 Y → J)
    (m : (j : J) → X →ₗ[𝔽] A j) (v : (j : J) → X → V j)
    (read : (j : J) → A j → V j → D) (hr : ∀ j x, read j (m j x) (v j x) = d x)
    {B : (j : J) → X →ₗ[𝔽] X →ₗ[𝔽] Y × V j}
    (hq : ∀ j, IsPolar (fun x ↦ (q x, v j x)) (B j)) :
    2 * tv (sample (fun x ↦ (d x, q x))) (joint (sample d) (fun _ ↦ uniform Y)) ≤
      ∑ j, Real.sqrt (∑ t ∈ (masks Y).erase 0 with group t = j, ∑ s ∈ masks (V j),
        ((2 : ℝ) ^ polarRank (m j) (B j) (t.coprod s))⁻¹) := by
  let p := sample (fun x ↦ (d x, q x))
  let r := joint (sample d) (fun _ ↦ uniform Y)
  let f (a : D) (y : Y) := 2 * best p r (a, y) - 1
  have hf (a : D) (y : Y) : f a y ^ 2 ≤ 1 := by
    unfold f best
    split <;> norm_num
  have he : 2 * tv p r = maskTerm d q ((masks Y).erase 0) f := by
    rw [maskTerm_erase, tv_eq_best]
    change _ = mean p (fun z ↦ 2 * best p r z - 1) - mean r (fun z ↦ 2 * best p r z - 1)
    rw [mean_scale, mean_scale, sub_sub_sub_cancel_right, mul_sub]
  refine he.le.trans ?_
  rw [maskTerm_partition d q _ f group]
  exact Finset.sum_le_sum fun j _ ↦
    maskTerm_le d q (m j) (v j) (read j) (hr j) (hq j) _ hf

end Partition

end

end LeanVM.Privacy
