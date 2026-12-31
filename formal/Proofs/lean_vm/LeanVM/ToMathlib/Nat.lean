/-
  LeanVM.ToMathlib.Nat

  General `Nat` lemmas Mathlib does not state, in Mathlib's namespace and naming.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Attr.Core
import Mathlib.Tactic.Push
import Mathlib.Data.Nat.Basic

namespace Nat

public section

/-- A mask of `k` bits from bit `lo` keeps the number's bits `lo` to `lo + k - 1`. -/
theorem and_two_pow_sub_one_mul (n k lo : ℕ) : n &&& (2 ^ k - 1) * 2 ^ lo = n / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : lo ≤ i
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    cases n.testBit i <;> simp
  · simp [h]

/-- Adding `2^e` to a number with bit `e` clear sets bit `e` and keeps the others. -/
theorem testBit_add_two_pow {x e : ℕ} (h : x.testBit e = false) (t : ℕ) :
    (x + 2 ^ e).testBit t = (x.testBit t || decide (t = e)) := by
  have hr : x % 2 ^ (e + 1) < 2 ^ e := Nat.lt_pow_two_of_testBit _ fun i hi ↦ by
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · simp [show ¬i < e + 1 by omega]
    · simp [h]
  have hx := (Nat.div_add_mod x (2 ^ (e + 1))).symm
  have hlt : 2 ^ e + x % 2 ^ (e + 1) < 2 ^ (e + 1) := by
    have := Nat.pow_succ 2 e
    omega
  rw [show x + 2 ^ e = 2 ^ (e + 1) * (x / 2 ^ (e + 1)) + (2 ^ e + x % 2 ^ (e + 1)) by omega,
    Nat.testBit_two_pow_mul_add _ hlt]
  conv_rhs => rw [hx, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  rcases lt_trichotomy t e with hte | rfl | hte
  · simp [Nat.lt_succ_of_lt hte, Nat.testBit_two_pow_add_gt hte, Nat.ne_of_lt hte]
  · have hb : (x % 2 ^ (t + 1)).testBit t = false := by rw [Nat.testBit_mod_two_pow]; simpa
    simp [Nat.testBit_two_pow_add_eq, hb]
  · simp [show ¬t < e + 1 by omega, (Nat.ne_of_lt hte).symm]

/-- Subtracting `2^e` from a number with bit `e` set clears bit `e` and keeps the others. -/
theorem testBit_sub_two_pow {x e : ℕ} (h : x.testBit e = true) (t : ℕ) :
    (x - 2 ^ e).testBit t = (x.testBit t && decide (t ≠ e)) := by
  have hx : 2 ^ e ≤ x := Nat.ge_two_pow_of_testBit h
  have hb : (x - 2 ^ e).testBit e = false := by
    have := Nat.testBit_two_pow_add_eq (x - 2 ^ e) e
    rw [Nat.add_sub_cancel' hx, h] at this
    simpa using this.symm
  have := testBit_add_two_pow hb t
  rw [Nat.sub_add_cancel hx] at this
  rw [this]
  by_cases hte : t = e
  · subst hte; simp [hb]
  · simp [hte]

end

end Nat
