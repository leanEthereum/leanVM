/-
  LeanVM.Core.Value.Conjugate

  The conjugation `s` of `E` over `K` with `s(y) = y²`, and its inverse, as the guest computes them
  from a word's limbs.
-/

module

public import LeanVM.Core.Value.Tower
public import Common.FieldLaws
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The conjugation of `E` over `K`

`y³ = y + 1` has its three roots in `E`: `y`, `y²` and `y² + y = (y²)²`. So `E` has a ring automorphism `s`
over `K` with `s(y) = y²` (`conjK`), and `s² = s⁻¹` takes `y` to `y² + y` (`unconjK`, `conjK_unconjK`). The
guest's `conjugate` computes either from the word's limbs, `x₀ + r·(x₁ + r·x₂)` for the root `r`
(`conjK_eq`, `unconjK_eq`): it hints `x₀` and `x₁`, derives the top limb and checks all three in `K`
(`limbs_iff`).

`conjK_fold`: a pair of words of `K` weighed by `α` and `1 + α` is `A·p + s(B'·p)` in the cell
`p = a + y·b` that holds it, for two constants of `α`.
-/

namespace LeanVM.Core.Value

open LeanVM.Parameters LeanVM.Protocol.Verifier

@[expose] public section

/-- The conjugation of `E` over `K` with `s(y) = y²`, in limbs. -/
def conjK (x : E) : E := E.ofLimbs (x.limb 0) (x.limb 2) (x.limb 1 + x.limb 2)

/-- Its inverse, which takes `y` to `y² + y`. -/
def unconjK (x : E) : E := E.ofLimbs (x.limb 0) (x.limb 1 + x.limb 2) (x.limb 1)

theorem conjK_unconjK (x : E) : conjK (unconjK x) = x := by
  conv_rhs => rw [eq_ofLimbs x]
  simp only [conjK, unconjK, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, ofLimbs_inj, true_and]
  linear_combination x.limb 1 * k_two

theorem conjK_add (a b : E) : conjK (a + b) = conjK a + conjK b := by
  rw [eq_ofLimbs a, eq_ofLimbs b, add_limbs]
  simp only [conjK, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, add_limbs, ofLimbs_inj, true_and]
  ring

theorem conjK_mul (a b : E) : conjK (a * b) = conjK a * conjK b := by
  rw [eq_ofLimbs a, eq_ofLimbs b, mul_limbs]
  simp only [conjK, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, mul_limbs, ofLimbs_inj]
  generalize a.limb 0 = a0, a.limb 1 = a1, a.limb 2 = a2, b.limb 0 = b0, b.limb 1 = b1, b.limb 2 = b2
  exact ⟨by linear_combination (-(a2 * b2)) * k_two, by linear_combination (-(a2 * b1) - a1 * b2 - a2 * b2) * k_two,
    by ring⟩

theorem conjK_ofK (a : K) : conjK (ofK a) = ofK a := by
  rw [ofK_eq_ofLimbs]
  simp [conjK]

theorem conjK_zero : conjK 0 = 0 := by rw [← ofK_zero, conjK_ofK]

theorem conjK_one : conjK 1 = 1 := by rw [← ofK_one, conjK_ofK]

theorem conjK_y : conjK y = y * y := by rw [y_mul_y, y_eq]; simp [conjK]

theorem conjK_sum {ι : Type*} (s : Finset ι) (f : ι → E) : conjK (∑ i ∈ s, f i) = ∑ i ∈ s, conjK (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using conjK_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, conjK_add, ih]

/-! ## From the limbs -/

/-- `conjugate(x, Y_SQ)`: `s(x)` from `x`'s limbs. -/
theorem conjK_eq (x : E) :
    ofK (x.limb 0) + E.ofLimbs 0 0 1 * (ofK (x.limb 1) + E.ofLimbs 0 0 1 * ofK (x.limb 2)) = conjK x := by
  simp only [conjK, ofK_eq_ofLimbs, mul_limbs, add_limbs, ofLimbs_inj]
  exact ⟨by ring, by ring, by ring⟩

/-- `conjugate(x, Y_CONJ)`: the inverse of `s` from `x`'s limbs. -/
theorem unconjK_eq (x : E) :
    ofK (x.limb 0) + E.ofLimbs 0 1 1 * (ofK (x.limb 1) + E.ofLimbs 0 1 1 * ofK (x.limb 2)) = unconjK x := by
  simp only [unconjK, ofK_eq_ofLimbs, mul_limbs, add_limbs, ofLimbs_inj]
  exact ⟨by linear_combination x.limb 2 * k_two, by linear_combination x.limb 2 * k_two,
    by linear_combination x.limb 2 * k_two⟩

private theorem limbs_top_ofLimbs (x0 x1 x2 c d : K) :
    ((E.ofLimbs x0 x1 x2 + ofK c) * y⁻¹ + ofK d) * y⁻¹ =
      E.ofLimbs (x0 + c + x1 + d + x2) (x0 + c) (x0 + c + x1 + d) := by
  simp only [ofK_eq_ofLimbs, add_limbs, ofLimbs_mul_y_inv, add_zero]

/-- **A word's limbs, pinned** (`conjugate`, `is_zero`): the hinted `a`, `b` and the derived
`((x + a)·y⁻¹ + b)·y⁻¹` all lie in `K` exactly when `a` and `b` are `x`'s two low limbs; the derived word is then
the top limb. -/
theorem limbs_iff (x a b : E) :
    IsInK a ∧ IsInK b ∧ IsInK (((x + a) * y⁻¹ + b) * y⁻¹) ↔ a = ofK (x.limb 0) ∧ b = ofK (x.limb 1) := by
  have key := limbs_top_ofLimbs (x.limb 0) (x.limb 1) (x.limb 2)
  rw [← eq_ofLimbs x] at key
  constructor
  · rintro ⟨ha, hb, ht⟩
    obtain ⟨c, rfl⟩ := (isInK_iff a).mp ha
    obtain ⟨d, rfl⟩ := (isInK_iff b).mp hb
    rw [key, isInK_ofLimbs_iff] at ht
    have hc := k_add_eq_zero_iff.mp ht.1
    have hd := ht.2
    rw [ht.1, zero_add] at hd
    rw [← hc, ← k_add_eq_zero_iff.mp hd]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨ofK_isInK _, ofK_isInK _, ?_⟩
    rw [key, isInK_ofLimbs_iff, k_add_self, zero_add, k_add_self]
    exact ⟨rfl, rfl⟩

/-- The derived limb is the top one. -/
theorem limbs_top (x : E) :
    ((x + ofK (x.limb 0)) * y⁻¹ + ofK (x.limb 1)) * y⁻¹ = ofK (x.limb 2) := by
  have key := limbs_top_ofLimbs (x.limb 0) (x.limb 1) (x.limb 2) (x.limb 0) (x.limb 1)
  rw [← eq_ofLimbs x] at key
  rw [key, ofK_eq_ofLimbs]
  simp only [k_add_self, zero_add]

/-! ## A cell's two lanes, weighed -/

/-- The factor of a cell in a fold by `α`: `y³ + y²·α`. -/
def cellWeight (α : E) : E := E.ofLimbs 1 1 0 + E.ofLimbs 0 0 1 * α

/-- The factor of a cell under the conjugation, `s⁻¹(y³ + y⁶·α)`, from `β = s⁻¹(α)`: `y⁵ + y³·β`. -/
def cellConjWeight (β : E) : E := E.ofLimbs 1 1 1 + E.ofLimbs 1 1 0 * β

/-- **A cell's two lanes, folded by `α`**: the cell `a + y·b` holds the odd lane `a` and the even lane `b`. -/
theorem conjK_fold (a b : K) (α : E) :
    α * ofK a + (1 + α) * ofK b =
      cellWeight α * E.ofLimbs a b 0 + conjK (cellConjWeight (unconjK α) * E.ofLimbs a b 0) := by
  rw [conjK_mul, cellConjWeight, conjK_add, conjK_mul, conjK_unconjK, cellWeight]
  conv_lhs => rw [eq_ofLimbs α]
  conv_rhs => rw [eq_ofLimbs α]
  generalize α.limb 0 = c0, α.limb 1 = c1, α.limb 2 = c2
  simp only [conjK, one_eq_ofLimbs, ofK_eq_ofLimbs, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, mul_limbs,
    add_limbs, ofLimbs_inj]
  exact ⟨by linear_combination (-a - a * c1 - c1 * b - c2 * b) * k_two, by linear_combination (-(c1 * a) - c1 * b - 2 * c2 * b - 2 * b - c0 * b - a - a * c2) * k_two,
    by linear_combination (-(c2 * a) - c2 * b - 2 * b - c0 * a - c0 * b - c1 * b - a) * k_two⟩

end
end LeanVM.Core.Value
