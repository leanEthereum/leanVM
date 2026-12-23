module

public import Spec.Prover.Execute
public import Common.FieldLaws
import Mathlib.Tactic.IntervalCases

/-!
# `F64::mul_by_g` and `F64::div_by_g`

The products by `g = x` and by `g⁻¹` that `cpu::hints` uses (`crates/prover/primitives/src/field/gf2_64.rs`):
`mulByG` shifts left and folds the bit past `x^63` with `x^4 + x^3 + x + 1` (`R64 = 0x1B`);
`divByG` unfolds that fold when bit `0` is set and shifts right. They are `K`'s products
(`mulByG_eq`, `divByG_eq`); the statement's `gInv` is `g⁻¹` (`gInv_eq`).
-/

namespace ProverAsm.Model.Hints

open LeanVM.Parameters LeanVM.Prover.Exec

@[expose] public section

/-- `F64::mul_by_g`. -/
def mulByG (x : K) : K := ⟨(x.lane <<< 1) ^^^ ((0x1B : UInt64) * (x.lane >>> 63))⟩

/-- `F64::div_by_g`. -/
def divByG (x : K) : K :=
  ⟨if x.lane &&& 1 = 1 then ((x.lane ^^^ 0x1B) >>> 1) ||| ((1 : UInt64) <<< 63)
    else x.lane >>> 1⟩

private theorem clmul_zero_left (n : Nat) (bhi blo hi lo : UInt64) :
    K.clmul n 0 bhi blo hi lo = (hi, lo) := by
  induction n generalizing bhi blo hi lo with
  | zero => rfl
  | succ n ih =>
    rw [K.clmul]
    simp only [UInt64.zero_and, UInt64.sub_self, UInt64.and_zero, UInt64.xor_zero,
      UInt64.zero_shiftRight]
    exact ih _ _ _ _

private theorem top_cases (y : UInt64) : y >>> 63 = 0 ∨ y >>> 63 = 1 := by
  have : (y >>> 63).toNat < 2 := by
    rw [UInt64.toNat_shiftRight]; have := y.toNat_lt; simp; omega
  rcases (by omega : (y >>> 63).toNat = 0 ∨ (y >>> 63).toNat = 1) with h | h
  · left; exact UInt64.toNat_inj.mp h
  · right; exact UInt64.toNat_inj.mp h

/-- **`mul_by_g` is the product by `g`.** -/
theorem mulByG_eq (x : K) : mulByG x = x * g := by
  rw [mul_comm]
  show mulByG x = K.mul g x
  unfold K.mul
  rw [show (64 : Nat) = 62 + 1 + 1 from rfl, K.clmul, K.clmul]
  simp only [show g.lane = 2 from rfl]
  simp only [show (2 : UInt64) >>> 1 >>> 1 = 0 from rfl, clmul_zero_left]
  rcases top_cases x.lane with h | h <;> simp [mulByG, K.reduce, K.tailLow, K.tailHigh, h]

/-- Bit `0` set makes `&&& 1` one. -/
private theorem and_one_eq_one {v : UInt64} (h : v.toBitVec.getLsbD 0 = true) : v &&& 1 = 1 := by
  rw [← UInt64.toBitVec_inj]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp [h]

/-- `mul_by_g` undoes `div_by_g`. -/
theorem mulByG_divByG (x : K) : mulByG (divByG x) = x := by
  cases x with | ofLane v =>
  simp only [mulByG, divByG, K.ofLane.injEq]
  split_ifs with h
  · have h0 : v.toBitVec.getLsbD 0 = true := by
      simpa using congrArg (fun u : UInt64 ↦ u.toBitVec.getLsbD 0) h
    have ht : (((v ^^^ 27) >>> 1 ||| (1 : UInt64) <<< 63) >>> 63) = 1 := by
      rw [← UInt64.toBitVec_inj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> simp
    rw [ht, ← UInt64.toBitVec_inj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    interval_cases i <;> simp [h0]
  · have h0 : v.toBitVec.getLsbD 0 = false := by
      by_contra hc
      exact h (and_one_eq_one (by simpa using hc))
    have ht : v >>> 1 >>> 63 = 0 := by
      rw [← UInt64.toBitVec_inj]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> simp
    rw [ht, ← UInt64.toBitVec_inj]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    interval_cases i
    · simpa using h0
    all_goals simp

/-- `g` is not zero. -/
theorem g_ne_zero : g ≠ 0 := by decide

/-- **The statement's `gInv` is `g⁻¹`.** -/
theorem gInv_eq : gInv = g⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mulByG_eq]; decide)

/-- **`div_by_g` is the product by `g⁻¹`.** -/
theorem divByG_eq (x : K) : divByG x = x * gInv := by
  rw [gInv_eq, eq_mul_inv_iff_mul_eq₀ g_ne_zero, ← mulByG_eq, mulByG_divByG]

end

end ProverAsm.Model.Hints
