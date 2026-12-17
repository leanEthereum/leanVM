module

public import LeanVM.Privacy.Quadratic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Quadratic measurements with binary outputs

The nonzero binary masks supply the character family of the switch comparison.
A translation in one coordinate proves orthogonality. The last bound needs only
the first difference identity on the output vector.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

variable {ι X C : Type*}

/-- The additive character on one bit. -/
def bitSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

/-- Addition of bits multiplies their signs. -/
theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  have hne : (1 : ZMod 2) ≠ 0 := by decide
  rcases cases a with rfl | rfl <;> rcases cases b with rfl | rfl <;>
    simp [bitSign, h, hne]

variable [Fintype ι]

/-- The sign of the inner product with a binary mask. -/
def parity (t a : ι → ZMod 2) : ℝ := bitSign (∑ i, t i * a i)

/-- Each sign is a character of its argument. -/
theorem parity_add (t a b : ι → ZMod 2) : parity t (a + b) = parity t a * parity t b := by
  simp only [parity, Pi.add_apply, mul_add, Finset.sum_add_distrib, bitSign_add]

/-- A translation of the mask introduces a fixed factor. -/
theorem parity_add_mask (s t a : ι → ZMod 2) :
    parity (s + t) a = parity s a * parity t a := by
  simp only [parity, Pi.add_apply, add_mul, Finset.sum_add_distrib, bitSign_add]

/-- The squared sign is one, including the zero mask. -/
theorem parity_square (t a : ι → ZMod 2) : parity t a * parity t a = 1 := by
  unfold parity bitSign
  split <;> simp

variable [DecidableEq ι]

/-- A nonzero word has zero mean sign when all masks are used. -/
theorem parity_cancel {a : ι → ZMod 2} (ha : a ≠ 0) : (∑ t, parity t a) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! he
    exact ha (funext he)
  let s : ι → ZMod 2 := fun j ↦ if i = j then 1 else 0
  have hs : parity s a = -1 := by
    simp [parity, bitSign, s, ite_mul, hi]
  have h : (∑ t, parity t a) = -(∑ t, parity t a) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addLeft s) _ _ fun t ↦ ?_
    change parity t a = -parity (s + t) a
    rw [parity_add_mask, hs, neg_one_mul, neg_neg]
  exact eq_zero_of_neg_eq h.symm

/-- The omitted constant mask accounts for the subtracted one. -/
theorem parity_orthogonal (a b : ι → ZMod 2) :
    (∑ t : {t : ι → ZMod 2 // t ≠ 0}, parity t a * parity t b) =
      (if a = b then (Fintype.card (ι → ZMod 2) : ℝ) else 0) - 1 := by
  let f := fun t ↦ parity t a * parity t b
  have h : ∑ t, f t = if a = b then (Fintype.card (ι → ZMod 2) : ℝ) else 0 := by
    by_cases he : a = b
    · simp [f, he, parity_square]
    have hab : a + b ≠ 0 := by
      intro hzero
      apply he
      funext i
      exact (show ∀ x y : ZMod 2, x + y = 0 → x = y by decide) _ _ (congrFun hzero i)
    simp only [f, ← parity_add, parity_cancel hab, ite_eq_right he]
  have hf : f 0 = 1 := by simp [f, parity, bitSign]
  rw [← h, ← hf, ← Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  exact (Finset.sum_subtype _ (by simp) f).symm

omit [DecidableEq ι] in
/-- Applying any mask to the first difference identity gives a quadratic sign. -/
theorem parity_quadratic [AddGroup X] (q : X → ι → ZMod 2) (t : ι → ZMod 2)
    (hq : ∀ h x y, q (x + y) + q (x + y + h) =
      (q x + q (x + h)) + ((q 0 + q (0 + h)) + (q y + q (y + h)))) :
    QuadraticSign (parity t ∘ q) where
  sign x := parity_square t (q x)
  affine h x y := by
    simpa only [parity_add, Function.comp_apply, diffSign] using congrArg (parity t) (hq h x y)

/-- Statistical distance for binary output, using the nonconstant mask tests only. -/
theorem tv_binary [Fintype X] [AddGroup X] [Fintype C] [DecidableEq C]
    (m : X → C) (q : X → ι → ZMod 2)
    (hm : ∀ x h, m x = m (x + h) ↔ m h = m 0)
    (hq : ∀ h x y, q (x + y) + q (x + y + h) =
      (q x + q (x + h)) + ((q 0 + q (0 + h)) + (q y + q (y + h)))) :
    (2 * tv (sample (fun x ↦ (m x, q x)))
      (joint (sample m) (fun _ ↦ uniform (ι → ZMod 2)))) ^ 2 ≤
      (Fintype.card C : ℝ) / Fintype.card X *
        ∑ t : {t : ι → ZMod 2 // t ≠ 0}, (flatCount m (parity t ∘ q) : ℝ) :=
  tv_quadratic m q (fun t : {t : ι → ZMod 2 // t ≠ 0} ↦ parity t) hm
    parity_orthogonal (fun t ↦ parity_quadratic q t hq)

end

end LeanVM.Privacy
