module

public import LeanVM.Protocol.Errors
import Mathlib.Basic.ENNReal.Inv

/-!
# The arithmetic of leanPCS's extraction bound

The statement's bound is `(Q + 2^15)/2^160 + (Q + 2^15)²/2^319` (`extractionBound`,
`Security/LeanPcsSoundness.lean`). With `N = Q + V` the queries of the adversary and the at most
`V < 2^15` permutation calls of the verifier:

* `linear_le`: the linear term `N · 2^-160` is at most the statement's;
* `quadratic_le`: the engine's failure term at a digest of 320 bits, `N (N + 1)/2^319`, the
  transfer's `rpmError N = N²/2^508` and the root hit's `N/2^320` are at most the statement's
  quadratic term, for `V + 2 ≤ 2^15` and `Q ≤ 2^160`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM
open scoped ENNReal

/-- **The linear term fits**: `N · 2^-160 ≤ (Q + 2^15) · 2^-160` for `N = Q + V`, `V < 2^15`. -/
theorem linear_le {Q V : ℕ} (hV : V < 2 ^ 15) :
    ((Q + V : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 ≤ (Q + 2 ^ 15 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 160 := by
  refine mul_le_mul' ?_ le_rfl
  have h : Q + V ≤ Q + 2 ^ 15 := by omega
  exact_mod_cast h

/-- `x / 2^319 + y / 2^508 + w / 2^320 ≤ z / 2^319` from `2^189 x + y + 2^188 w ≤ 2^189 z`. -/
theorem div_add_div_le {x y w z : ℕ} (h : x * 2 ^ 189 + y + w * 2 ^ 188 ≤ z * 2 ^ 189) :
    (x : ℝ≥0∞) / 2 ^ 319 + (y : ℝ≥0∞) / 2 ^ 508 + (w : ℝ≥0∞) / 2 ^ 320 ≤
      (z : ℝ≥0∞) / 2 ^ 319 := by
  have e : ∀ v : ℕ, (v : ℝ≥0∞) / 2 ^ 319 = ((v * 2 ^ 189 : ℕ) : ℝ≥0∞) / 2 ^ 508 := fun v ↦ by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ≥0∞) ^ 508 = 2 ^ 319 * 2 ^ 189 by rw [← pow_add],
      ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]
  have e' : (w : ℝ≥0∞) / 2 ^ 320 = ((w * 2 ^ 188 : ℕ) : ℝ≥0∞) / 2 ^ 508 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ≥0∞) ^ 508 = 2 ^ 320 * 2 ^ 188 by rw [← pow_add],
      ENNReal.mul_div_mul_right _ _ (by positivity) (by simp)]
  rw [e x, e z, e', ENNReal.div_add_div_same, ENNReal.div_add_div_same, ← Nat.cast_add,
    ← Nat.cast_add]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr h) _

/-- **The quadratic terms fit**: the engine's failure term `N (N + 1) / 2^319`, the transfer's
`rpmError N` and the root hit's `N / 2^320`, at `N = Q + V` with `V + 2 ≤ 2^15`, are at most the
statement's `(Q + 2^15)² / 2^319` for `Q ≤ 2^160`. -/
theorem quadratic_le {Q V : ℕ} (hV : V + 2 ≤ 2 ^ 15) (hQ : Q ≤ 2 ^ 160) :
    (((Q + V) * (Q + V + 1) : ℕ) : ℝ≥0∞) / 2 ^ 319 + rpmError (Q + V) +
        ((Q + V : ℕ) : ℝ≥0∞) / 2 ^ 320 ≤
      (Q + 2 ^ 15 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 319 := by
  set N := Q + V with hN
  have hN2 : N + 2 ≤ Q + 2 ^ 15 := by omega
  have h1 : (N + 2) * (N + 2) ≤ (Q + 2 ^ 15) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hN2 hN2
  have hN161 : N ≤ 2 ^ 161 := by
    have : (2 : ℕ) ^ 161 = 2 * 2 ^ 160 := by norm_num
    omega
  have h2 : N * N ≤ N * 2 ^ 189 :=
    (Nat.mul_le_mul_left _ hN161).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
  have h3 : N * 2 ^ 188 ≤ N * 2 ^ 189 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hn : N * (N + 1) * 2 ^ 189 + N ^ 2 + N * 2 ^ 188 ≤ (Q + 2 ^ 15) ^ 2 * 2 ^ 189 :=
    calc N * (N + 1) * 2 ^ 189 + N ^ 2 + N * 2 ^ 188
        ≤ N * (N + 1) * 2 ^ 189 + N * 2 ^ 189 + N * 2 ^ 189 := by
          rw [pow_two]
          exact Nat.add_le_add (Nat.add_le_add_left h2 _) h3
      _ ≤ (N + 2) * (N + 2) * 2 ^ 189 := by nlinarith
      _ ≤ (Q + 2 ^ 15) ^ 2 * 2 ^ 189 := Nat.mul_le_mul_right _ h1
  have hL : rpmError N = ((N ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 508 := by
    unfold rpmError
    rw [Nat.cast_pow]
  have hR : (Q + 2 ^ 15 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 319 =
      (((Q + 2 ^ 15) ^ 2 : ℕ) : ℝ≥0∞) / 2 ^ 319 := by
    rw [← ENNReal.inv_pow, ← div_eq_mul_inv, Nat.cast_pow, Nat.cast_add, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hL, hR]
  exact div_add_div_le hn

end LeanPcs

end
