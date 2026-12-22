module

public import NativeVm.Equiv.Multilinear
public import Spec.Verifier.Keccak
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

public section

namespace NativeVm.Equiv.Keccak

open LeanVM.Parameters LeanVM.Protocol Finset

/-- The first six coordinates select the slice; the rest select the lane. -/
theorem eqKernel_lane_slice (p : List E) (j : ℕ) :
    (Verifier.eqKernel p).getD j 0 =
      (Verifier.eqKernel (p.drop 6)).getD (j / 64) 0 *
        (Verifier.eqKernel (p.take 6)).getD (j % 64) 0 := by
  by_cases hp : 6 ≤ p.length
  · have hlo : (p.take 6).length = 6 := by simp [Nat.min_eq_left hp]
    have hpow : 2 ^ p.length = 64 * 2 ^ (p.drop 6).length := by
      conv_lhs => rw [← List.take_append_drop 6 p, List.length_append, hlo, pow_add]
      rfl
    have hb : j < 2 ^ p.length ↔ j / 64 < 2 ^ (p.drop 6).length := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64), hpow, Nat.mul_comm 64]
    have hsplit : eqAt p j = eqAt (p.take 6) (j % 64) * eqAt (p.drop 6) (j / 64) := by
      conv_lhs => rw [← List.take_append_drop 6 p, eqAt_append, hlo]
      rw [eqAt_mod (p.take 6) j, hlo]
      rfl
    simp only [eqKernel_getD, hlo, hb, hsplit]
    rw [ite_eq_left (show j % 64 < 2 ^ 6 by omega)]
    split <;> simp [mul_comm]
  · have hs : p.length ≤ 6 := by omega
    have hb : 2 ^ p.length ≤ 64 := Nat.pow_le_pow_right (by native_decide) hs
    rw [List.take_of_length_le hs, List.drop_eq_nil_of_le hs]
    by_cases hj : j < 64
    · rw [Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      simp only [eqKernel_getD, List.length_nil, pow_zero, Nat.zero_lt_one,
        ite_true, eqAt_nil, one_mul]
    · have hq : ¬ j / 64 < 1 := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 64)]; simpa using hj
      simp only [eqKernel_getD, List.length_nil, pow_zero, hq,
        show ¬ j < 2 ^ p.length by omega, ite_false, zero_mul]

private theorem foldl_add_range (l : List E) :
    l.foldl (· + ·) 0 = ∑ i ∈ range l.length, l.getD i 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, List.length_append,
      List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun i hi ↦ (getD_append_left (mem_range.1 hi)).symm
    · simp [List.getD_eq_getElem?_getD]

private theorem dot_take_range (n : ℕ) (a b : List E) :
    Verifier.dot (a.take n) b = ∑ i ∈ range n, a.getD i 0 * b.getD i 0 := by
  unfold Verifier.dot
  rw [foldl_add_range, List.length_zipWith, List.length_take]
  refine (sum_congr rfl fun i hi ↦ ?_).trans (sum_subset ?_ ?_)
  · have hi := mem_range.1 hi
    have hn : i < n := by omega
    have ha : i < a.length := by omega
    have hb : i < b.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_take_of_lt hn,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  · intro i hi
    rw [mem_range] at hi ⊢
    omega
  · intro i hi hnot
    have hi := mem_range.1 hi
    simp only [mem_range] at hnot
    rcases (show a.length ≤ i ∨ b.length ≤ i by omega) with ha | hb
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none ha]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hb]

private theorem sum_range_blocks (m n : ℕ) (f : ℕ → E) :
    ∑ i ∈ range (m * n), f i = ∑ b ∈ range m, ∑ z ∈ range n, f (b * n + z) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- The statement's bit dot product, evaluated as a dot product per lane. -/
theorem localDot_factored (p w : List E) :
    ∑ lane ∈ range 25, (Verifier.eqKernel (p.drop 6)).getD lane 0 *
      ∑ z ∈ range 64, (Verifier.eqKernel (p.take 6)).getD z 0 * w.getD (64 * lane + z) 0 =
        Verifier.dot ((Verifier.eqKernel p).take Verifier.keccakBits) w := by
  rw [dot_take_range, show Verifier.keccakBits = 25 * 64 by rfl, sum_range_blocks]
  refine sum_congr rfl fun lane _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun z hz ↦ ?_
  have hz := mem_range.1 hz
  rw [eqKernel_lane_slice p (lane * 64 + z), show (lane * 64 + z) / 64 = lane by omega,
    show (lane * 64 + z) % 64 = z by omega, Nat.mul_comm lane 64, mul_assoc]

/-- A shift along a row changes the lane but not the slice. -/
theorem along_lane_slice (j k : ℕ) :
    Verifier.keccakAlong j k / 64 = Verifier.keccakAlong (64 * (j / 64)) k / 64 ∧
      Verifier.keccakAlong j k % 64 = j % 64 := by
  unfold Verifier.keccakAlong
  simp only [Nat.mul_comm 64 (j / 64), Nat.mul_div_cancel _ (by decide : 0 < 64)]
  constructor <;> omega

end NativeVm.Equiv.Keccak
