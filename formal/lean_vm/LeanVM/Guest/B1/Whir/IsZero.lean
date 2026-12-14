/-
  LeanVM.Guest.B1.Whir.IsZero

  B1 for `is_zero`: `1` at a zero word, else `0`.
-/

module

public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.B1.Whir.IsZeroDef
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreData
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# `is_zero`

Its body hints the word's two low limbs `l₀`, `l₁`, derives its top limb `((w + l₀)·y⁻¹ + l₁)·y⁻¹`
and checks all three in `K`: the representation `c₀ + c₁·y + c₂·y²` is unique, so they are `w`'s
limbs (`limbs_iff`), and it tests them against zero in turn. `vc` computes its condition; the hints
are forced, so the relation is its meaning, `is_zero_iff`: both its soundness and its
completeness.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-- The derived top limb `((w + c)·y⁻¹ + d)·y⁻¹`, in limbs. -/
private theorem top_ofK (w : E) (c d : K) :
    ((w + ofK c) * y⁻¹ + ofK d) * y⁻¹ =
      E.ofLimbs (w.limb 0 + c + w.limb 1 + d + w.limb 2) (w.limb 0 + c) (w.limb 0 + c + w.limb 1 + d) := by
  rw [add_ofK_mul_y_inv w c, ofK_eq_ofLimbs d, add_limbs, ofLimbs_mul_y_inv, ofLimbs_inj]
  exact ⟨by ring, by ring, by ring⟩

/-- **`is_zero`'s limbs**: hinted `l₀`, `l₁` and the derived top limb all lie in `K` exactly when
they are the word's limbs. -/
theorem limbs_iff (w l0 l1 : E) :
    IsInK l0 ∧ IsInK l1 ∧ IsInK (((w + l0) * y⁻¹ + l1) * y⁻¹) ↔
      l0 = ofK (w.limb 0) ∧ l1 = ofK (w.limb 1) := by
  constructor
  · rintro ⟨h0, h1, ht⟩
    obtain ⟨c, rfl⟩ := (isInK_iff l0).mp h0
    obtain ⟨d, rfl⟩ := (isInK_iff l1).mp h1
    rw [top_ofK, isInK_ofLimbs_iff] at ht
    have hc : c = w.limb 0 := (k_add_eq_zero_iff.mp ht.1).symm
    subst hc
    rw [k_add_self, zero_add] at ht
    exact ⟨rfl, by rw [k_add_eq_zero_iff.mp ht.2]⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨ofK_isInK _, ofK_isInK _, ?_⟩
    rw [top_ofK, isInK_ofLimbs_iff, k_add_self, zero_add, k_add_self]
    exact ⟨rfl, rfl⟩

/-- With its two low limbs, the derived top limb is the word's. -/
private theorem top_eq (w : E) :
    ((w + ofK (w.limb 0)) * y⁻¹ + ofK (w.limb 1)) * y⁻¹ = ofK (w.limb 2) := by
  rw [top_ofK, k_add_self, zero_add, k_add_self, zero_add, ofK_eq_ofLimbs]

private theorem e_eq_zero_iff (w : E) : w = 0 ↔ w.limb 0 = 0 ∧ w.limb 1 = 0 ∧ w.limb 2 = 0 := by
  conv_lhs => rw [eq_ofLimbs w, zero_eq_ofLimbs, ofLimbs_inj]

/-- **`is_zero`'s core IR is its meaning.** -/
theorem is_zero_iff (rd : Reader) (args rets : List E) :
    coreProgram.Rel rd fn_idx% «is_zero» args rets ↔ MeaningIsZero args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «is_zero») rfl)]
  rcases args with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> vc [word_y_inv, word_one, word_zero] <;> simp only [MeaningIsZero]
  have hz : IsInK (0 : E) := by simpa using ofK_isInK 0
  constructor
  · rintro ⟨x1, x2, k1, k2, kt, -, -, h⟩
    obtain ⟨rfl, rfl⟩ := (limbs_iff w x1 x2).mp ⟨k1, k2, kt⟩
    rw [top_eq] at h
    by_cases h0 : w.limb 0 = 0 <;> by_cases h1 : w.limb 1 = 0 <;> by_cases h2 : w.limb 2 = 0 <;>
      simp_all [e_eq_zero_iff]
  · rintro rfl
    refine ⟨ofK (w.limb 0), ofK (w.limb 1), ofK_isInK _, ofK_isInK _, ?_⟩
    rw [top_eq]
    refine ⟨ofK_isInK _, ofK_isInK _, ofK_isInK _, ?_⟩
    by_cases h0 : w.limb 0 = 0 <;> by_cases h1 : w.limb 1 = 0 <;> by_cases h2 : w.limb 2 = 0 <;>
      simp_all [e_eq_zero_iff, ofK_isInK]

end
end LeanVM.Guest.B1
