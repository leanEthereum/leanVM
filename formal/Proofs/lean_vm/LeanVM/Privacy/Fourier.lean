module

public import LeanVM.Privacy.Binary
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# The binary Fourier bound for quadratic measurements

Apply the comparison of `doc/zk/recursion/compression.md` to arbitrary finite binary
vector spaces. The linear disclosure may have dependent coordinates. The rank counts
all columns of the polar form with only its rows restricted to the disclosure kernel.
-/

@[expose] public section
namespace LeanVM.Privacy
open LinearMap Module
noncomputable section
local notation "𝔽" => ZMod 2
variable {X C Y : Type*} [AddCommGroup X] [Module 𝔽 X]
    [AddCommGroup Y] [Module 𝔽 Y] [AddCommGroup C] [Module 𝔽 C]

/-- All binary linear functionals on the measurement space, including zero. -/
def masks (Y : Type*) [AddCommGroup Y] [Module 𝔽 Y] [Fintype Y] [DecidableEq Y] :
    Finset (Dual 𝔽 Y) :=
  (FunLike.fintype (Dual 𝔽 Y)).elems

/-- The Walsh character indexed by a binary linear functional. -/
def walsh (t : Dual 𝔽 Y) (y : Y) : ℝ := bitSign (t y)

/-- The character of a sum is the product of the two signs. -/
theorem walsh_add (t : Dual 𝔽 Y) (a b : Y) :
    walsh t (a + b) = walsh t a * walsh t b := by
  simp only [walsh, map_add, bitSign_add]

/-- Adding masks also multiplies the signs. -/
theorem walsh_add_mask (s t : Dual 𝔽 Y) (a : Y) :
    walsh (s + t) a = walsh s a * walsh t a :=
  bitSign_add _ _

/-- Every Walsh character takes values in `{1, -1}`. -/
theorem walsh_square (t : Dual 𝔽 Y) (a : Y) : walsh t a * walsh t a = 1 := by
  rw [← walsh_add, ZModModule.add_self]
  simp [walsh, bitSign]

/-- The kernel of the character is the kernel of the linear functional. -/
theorem walsh_eq_one (t : Dual 𝔽 Y) (a : Y) : walsh t a = 1 ↔ t a = 0 := by
  by_cases h : t a = 0 <;> simp [walsh, bitSign, h]
  exact ne_of_lt (lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one)

section Characters

variable [Fintype Y] [DecidableEq Y]

/-- Every binary functional occurs in the sum. -/
@[simp] theorem mem_masks (t : Dual 𝔽 Y) : t ∈ masks Y :=
  (FunLike.fintype (Dual 𝔽 Y)).complete _

/-- The number of masks equals the number of possible outcomes. -/
theorem card_masks : (masks Y).card = Fintype.card Y := by
  let := FunLike.fintype (Dual 𝔽 Y)
  change Fintype.card (Dual 𝔽 Y) = _
  rw [Module.card_eq_pow_finrank (K := 𝔽), Subspace.dual_finrank_eq,
    Module.card_eq_pow_finrank (K := 𝔽) (V := Y)]

/-- At any nonzero vector, translation by a separating functional negates the sum. -/
private theorem walsh_cancel {a : Y} (ha : a ≠ 0) : ∑ t ∈ masks Y, walsh t a = 0 := by
  obtain ⟨s, hs⟩ := Module.Projective.exists_dual_ne_zero 𝔽 ha
  have he : walsh s a = -1 := by simp [walsh, bitSign, hs]
  apply eq_zero_of_neg_eq
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_equiv (Equiv.addLeft s) (by simp) fun t _ ↦ ?_
  change -walsh t a = walsh (s + t) a
  rw [walsh_add_mask, he, neg_one_mul]

/-- Summing the products of signs detects equality of the two outcomes. -/
theorem walsh_orthogonal (a b : Y) :
    (∑ t ∈ masks Y, walsh t a * walsh t b) =
      if a = b then (Fintype.card Y : ℝ) else 0 := by
  by_cases he : a = b
  · simp [he, walsh_square, card_masks]
  have hn : a + b ≠ 0 := by rwa [← ZModModule.sub_eq_add, sub_ne_zero]
  simp only [← walsh_add, walsh_cancel hn, ite_eq_right he]

/-- Omitting the constant character subtracts one from the equality test. -/
theorem walsh_nonzero (a b : Y) :
    (∑ t : (masks Y).erase 0, walsh t a * walsh t b) =
      (if a = b then (Fintype.card Y : ℝ) else 0) - 1 := by
  rw [← Finset.sum_subtype _ (fun t ↦ Iff.rfl) (fun t ↦ walsh t a * walsh t b),
    Finset.sum_erase_eq_sub (mem_masks _), walsh_orthogonal]
  simp [walsh, bitSign]

end Characters

/-- The mixed differences of `q` agree with the bilinear map `B`. -/
def IsPolar (q : X → Y) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y) : Prop :=
  ∀ h x, q x + q (x + h) = q 0 + q h + B h x

/-- Affine terms preserve the polar form of a quadratic map. -/
theorem isPolar_affine (Q : QuadraticMap 𝔽 X Y) (l : X →ₗ[𝔽] Y) (c : Y) :
    IsPolar (fun x ↦ c + l x + Q x) Q.polarBilin := by
  intro h x
  dsimp only
  rw [map_add, map_zero, Q.map_zero, add_comm x h, QuadraticMap.map_add Q,
    ← QuadraticMap.polarBilin_apply_apply]
  calc
    _ = c + c + l h + Q h + Q.polarBilin h x + (l x + l x) + (Q x + Q x) := by abel
    _ = _ := by rw [ZModModule.add_self (l x), ZModModule.add_self (Q x)]; abel

variable {q : X → Y} {B : X →ₗ[𝔽] X →ₗ[𝔽] Y}

/-- The linear part of a first difference is the character of a polar row. -/
theorem IsPolar.diff (hq : IsPolar q B) (t : Dual 𝔽 Y) (h x : X) :
    diffSign (walsh t ∘ q) h x =
      diffSign (walsh t ∘ q) h 0 * walsh t (B h x) := by
  simp only [diffSign, Function.comp_apply, ← walsh_add, hq h x, zero_add]

/-- Every masked quadratic measurement satisfies the first difference identity. -/
theorem IsPolar.quadratic (hq : IsPolar q B) (t : Dual 𝔽 Y) :
    QuadraticSign (walsh t ∘ q) where
  sign x := walsh_square _ _
  affine h x y := by
    have hs : diffSign (walsh t ∘ q) h 0 * diffSign (walsh t ∘ q) h 0 = 1 := by
      simp only [diffSign, Function.comp_apply, ← walsh_add]
      simp [ZModModule.add_self, walsh, bitSign]
    rw [hq.diff t h (x + y), hq.diff t h x, hq.diff t h y, map_add, walsh_add,
      ← mul_assoc (diffSign _ h 0) (diffSign _ h 0), hs, one_mul, mul_assoc]

/-- The row at a shift preserving the disclosure is a functional on all inputs. -/
def polarRows (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y) (t : Dual 𝔽 Y) :
    ker m →ₗ[𝔽] Dual 𝔽 X :=
  (B.compr₂ t).domRestrict (ker m)

/-- Evaluate the masked polar form at a shift and an unrestricted base point. -/
theorem polarRows_apply (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y)
    (t : Dual 𝔽 Y) (h : ker m) (x : X) : polarRows m B t h x = t (B h x) := rfl

/-- The binary rank in the asymmetric comparison of `doc/zk/recursion/shared.md`. -/
def polarRank (m : X →ₗ[𝔽] C) (B : X →ₗ[𝔽] X →ₗ[𝔽] Y) (t : Dual 𝔽 Y) : ℕ :=
  finrank 𝔽 (range (polarRows m B t))

variable (m : X →ₗ[𝔽] C)

/-- A constant first difference contributes exactly one zero polar row. -/
theorem IsPolar.flat_iff (hq : IsPolar q B) (t : Dual 𝔽 Y) (h : X) :
    flat m (walsh t ∘ q) h ↔ ∃ hh : h ∈ ker m, polarRows m B t ⟨h, hh⟩ = 0 := by
  have hn : diffSign (walsh t ∘ q) h 0 ≠ 0 := by
    simp only [diffSign, Function.comp_apply, ← walsh_add]
    exact (mul_ne_zero_iff.mp ((walsh_square t _).symm ▸ one_ne_zero)).1
  have he (x : X) : diffSign (walsh t ∘ q) h x = diffSign (walsh t ∘ q) h 0 ↔
      t (B h x) = 0 := by
    rw [hq.diff t h x, mul_eq_left₀ hn, walsh_eq_one]
  simp only [flat, map_zero, he]
  exact ⟨fun ⟨hm, hf⟩ ↦ ⟨hm, LinearMap.ext hf⟩, fun ⟨hm, hf⟩ ↦ ⟨hm, DFunLike.congr_fun hf⟩⟩

variable [Fintype X]

/-- Count flat shifts via the kernel of the restricted row map. -/
theorem IsPolar.flatCount_eq (hq : IsPolar q B) (t : Dual 𝔽 Y) :
    flatCount m (walsh t ∘ q) = Nat.card (ker (polarRows m B t)) := by
  classical
  let e := Equiv.subtypeSubtypeEquivSubtypeExists (· ∈ ker m)
    (fun h ↦ polarRows m B t h = 0)
  have e' : ker (polarRows m B t) ≃ {h // flat m (walsh t ∘ q) h} :=
    e.trans (Equiv.subtypeEquivRight fun h ↦ (hq.flat_iff m t h).symm)
  rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- Rank-nullity gives the reciprocal image size, including a rank of zero. -/
theorem IsPolar.inverse_rank (hq : IsPolar q B) (t : Dual 𝔽 Y) :
    (Nat.card (range m) : ℝ) / Fintype.card X * flatCount m (walsh t ∘ q) =
      ((2 : ℝ) ^ polarRank m B t)⁻¹ := by
  rw [hq.flatCount_eq]
  have hd : finrank 𝔽 (range m) + finrank 𝔽 (ker (polarRows m B t)) + polarRank m B t =
      finrank 𝔽 X := by
    rw [polarRank, add_assoc, add_comm (finrank 𝔽 (ker _)),
      (polarRows m B t).finrank_range_add_finrank_ker, m.finrank_range_add_finrank_ker]
  have he : Nat.card (range m) * Nat.card (ker (polarRows m B t)) *
      2 ^ polarRank m B t = Fintype.card X := by
    rw [← Nat.card_eq_fintype_card (α := X), Module.natCard_eq_pow_finrank (K := 𝔽),
      Module.natCard_eq_pow_finrank (K := 𝔽) (V := ker (polarRows m B t)),
      Module.natCard_eq_pow_finrank (K := 𝔽) (V := X),
      Nat.card_eq_fintype_card (α := 𝔽), ZMod.card, ← pow_add, ← pow_add, hd]
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_mul_eq_mul_div, div_eq_iff hn]
  have h := congrArg (Nat.cast : ℕ → ℝ) he
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← h, mul_comm ((2 : ℝ) ^ _)⁻¹, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

section Readout

variable {R D Z : Type*} [Fintype R] [Nonempty R] [Fintype D] [DecidableEq D] [Fintype Z]

/-- Testing a sample is testing the deterministic output of a uniform input. -/
theorem mean_sample (f : R → D) (g : D → ℝ) :
    mean (sample f) g = mean (uniform R) (fun x ↦ g (f x)) := by
  rw [sample, mean_step]
  simp [mean, fixed, ite_mul]

/-- A joint experiment first samples the disclosure, then uses the selected row. -/
theorem mean_joint_sample (f : R → D) (K : D → Law Z) (g : D × Z → ℝ) :
    mean (joint (sample f) K) g =
      mean (uniform R) (fun x ↦ mean (K (f x)) (fun y ↦ g (f x, y))) := by
  rw [← mean_sample f (fun d ↦ mean (K d) (fun y ↦ g (d, y)))]
  simp only [mean, joint, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

/-- Applying the same function to the disclosure in both experiments contracts distance. -/
private theorem tv_disclosure {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty Z] [DecidableEq Z] (f : R → D) (v : R → Z) (π : D → A) :
    tv (sample (fun x ↦ (π (f x), v x))) (joint (sample (π ∘ f)) (fun _ ↦ uniform Z)) ≤
      tv (sample (fun x ↦ (f x, v x))) (joint (sample f) (fun _ ↦ uniform Z)) := by
  let g := best (sample (fun x ↦ (π (f x), v x))) (joint (sample (π ∘ f)) (fun _ ↦ uniform Z))
  rw [tv_eq_best]
  refine le_of_eq_of_le ?_ (mean_sub_le_tv _ _ (f := fun z ↦ g (π z.1, z.2))
    fun z ↦ best_bounds _ _ _)
  simp only [mean_sample, mean_joint_sample, Function.comp_apply, g]

end Readout

variable [Fintype C] [DecidableEq C] [Fintype Y] [DecidableEq Y]

/-- Jointly reveal the linear data and quadratic outputs of a uniform input.
The squared distance to refreshing all quadratic outputs, multiplied by four,
is bounded by the sum of the reciprocal sizes of the nonzero polar images.
Only the shifts lie in the disclosure kernel. The disclosure need not be onto. -/
theorem tv_fourier (hq : IsPolar q B) :
    (2 * tv (sample (fun x ↦ (m x, q x))) (joint (sample m) (fun _ ↦ uniform Y))) ^ 2 ≤
      ∑ t ∈ (masks Y).erase 0, ((2 : ℝ) ^ polarRank m B t)⁻¹ := by
  classical
  have hshift (x h : X) : m.rangeRestrict x = m.rangeRestrict (x + h) ↔
      m.rangeRestrict h = m.rangeRestrict 0 := by
    rw [map_add, map_zero, eq_comm, add_eq_left]
  have htv := tv_disclosure m.rangeRestrict q (fun x ↦ x.val)
  refine (pow_le_pow_left₀ (mul_nonneg (by norm_num) (tv_nonneg _ _))
    (mul_le_mul_of_nonneg_left htv (by norm_num)) 2).trans ?_
  refine (tv_quadratic m.rangeRestrict q (fun t : (masks Y).erase 0 ↦ walsh t)
    hshift walsh_nonzero (fun t ↦ hq.quadratic t)).trans_eq ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort ((masks Y).erase 0)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have e := hq.inverse_rank m.rangeRestrict t
  rw [show range m.rangeRestrict = ⊤ from m.range_rangeRestrict,
    Nat.card_congr (Submodule.topEquiv (R := 𝔽) (M := range m)).toEquiv,
    Nat.card_eq_fintype_card] at e
  have hr : polarRank m.rangeRestrict B t = polarRank m B t :=
    congrArg (fun p : Submodule 𝔽 X ↦ finrank 𝔽 (range ((B.compr₂ t.val).domRestrict p)))
      m.ker_rangeRestrict
  rwa [hr] at e

/-- A quadratic map with any linear and constant terms satisfies the same bound.
Every term of the bound is independent of the affine part. -/
theorem tv_quadraticMap (Q : QuadraticMap 𝔽 X Y) (l : X →ₗ[𝔽] Y) (c : Y) :
    (2 * tv (sample (fun x ↦ (m x, c + l x + Q x)))
      (joint (sample m) (fun _ ↦ uniform Y))) ^ 2 ≤
      ∑ t ∈ (masks Y).erase 0, ((2 : ℝ) ^ polarRank m Q.polarBilin t)⁻¹ :=
  tv_fourier m (isPolar_affine Q l c)

end

end LeanVM.Privacy
