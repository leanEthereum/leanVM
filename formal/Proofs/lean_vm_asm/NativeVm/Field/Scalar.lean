module

public import NativeVm.Model.Field
public import NativeVm.Field.Basic
import Mathlib.Tactic.NormNum

/-! # The lane model of the statement's fields -/

@[expose] public section

open LeanVM.Parameters NativeVm.Model

namespace NativeVm.Field

/-- The mask for the bit shifted out of `u` folds it as in the field reduction. -/
private theorem fold_bit (u h : UInt64) (hh : h = 0 ∨ h = 1) :
    u ^^^ ((0 - h) &&& 0x1B) = K.reduce h u := by
  rcases hh with rfl | rfl
  · simp [K.reduce, K.tailLow, K.tailHigh]
  · have e1 : K.tailHigh 1 = 0 := by native_decide
    have e2 : K.tailLow 1 = 0x1B := by native_decide
    have e3 : K.tailLow 0 = 0 := by native_decide
    have e4 : ((0 : UInt64) - 1) &&& 0x1B = 0x1B := by native_decide
    rw [K.reduce, e1, e2, e3, e4, UInt64.xor_zero]

/-- `mulX` is the statement's product by `x`. -/
theorem mulX_eq_mul (t : UInt64) : mulX t = (K.ofLane 2 * K.ofLane t).lane := by
  show _ = K.reduce (K.clmul 64 2 0 t 0 0).1 (K.clmul 64 2 0 t 0 0).2
  rw [clmul_two]
  have h2 : (t >>> 63).toNat < 2 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have := t.toNat_lt
    norm_num
    omega
  have hh : t >>> 63 = 0 ∨ t >>> 63 = 1 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
    · left; exact UInt64.toNat_inj.mp (by simpa using h3)
    · right; exact UInt64.toNat_inj.mp (by simpa using h3)
  exact fold_bit _ _ hh

/-- `mulX` multiplies by `g = x` in `K`. -/
theorem ofLane_mulX (t : UInt64) : K.ofLane (mulX t) = g * K.ofLane t := by
  rw [mulX_eq_mul, ofLane_lane]
  rfl

end NativeVm.Field

namespace NativeVm.Equiv.EW

open NativeVm.Field LeanVM.Protocol

/-- Decode the three machine lanes into the three statement limbs. -/
theorem toE_mk (c0 c1 c2 : UInt64) :
    (EW.mk c0 c1 c2).toE = E.ofLimbs (K.ofLane c0) (K.ofLane c1) (K.ofLane c2) := rfl

/-- Lane-wise XOR is addition in `E`. -/
@[simp] theorem toE_add (a b : EW) : (a + b).toE = a.toE + b.toE :=
  eOf_add a.c0 a.c1 a.c2 b.c0 b.c1 b.c2

/-- The model's cubic reduction computes the product in `E`. -/
@[simp] theorem toE_mul (a b : EW) : (a * b).toE = a.toE * b.toE := by
  have h (x z : UInt64) : K.ofLane (kmul x z) = K.ofLane x * K.ofLane z := rfl
  show (EW.mul a b).toE = _
  simp only [EW.mul, EW.toE, mul_limbs, ofLane_xor, h]
  congr 1 <;> ac_rfl

/-- The single-lane model word embeds the base field into `E`. -/
@[simp] theorem toE_ofK (a : UInt64) : (EW.ofK a).toE = ofK (K.ofLane a) :=
  (ofK_eq_ofLimbs _).symm

/-- The all-zero word represents zero in `E`. -/
@[simp] theorem toE_zero : (0 : EW).toE = 0 := eOf_zero

/-- The machine word `(1, 0, 0)` represents one in `E`. -/
@[simp] theorem toE_one : (1 : EW).toE = 1 := eOf_one

/-- A natural-number word uses its low 64 bits as the base-field lane. -/
@[simp] theorem toE_ofNat (n : ℕ) : (EW.ofNat n).toE = Verifier.eOfNat n := by
  rw [EW.ofNat, toE_ofK]
  rfl

/-- Encoding and then decoding an element of `E` preserves it. -/
@[simp] theorem toE_ofE (x : E) : (EW.ofE x).toE = x := eOf_lanes x

/-- Decoding and then encoding a machine word preserves all three lanes. -/
@[simp] theorem ofE_toE (x : EW) : EW.ofE x.toE = x := by
  cases x
  rfl

/-- The three lanes are determined by the field element they represent. -/
theorem toE_injective : Function.Injective EW.toE := fun a b h ↦ by
  rw [← ofE_toE a, h, ofE_toE]

@[simp] theorem toE_inj {a b : EW} : a.toE = b.toE ↔ a = b := toE_injective.eq_iff

@[simp] theorem limb0_toE (x : EW) : x.toE.limb 0 = K.ofLane x.c0 := rfl

@[simp] theorem limb1_toE (x : EW) : x.toE.limb 1 = K.ofLane x.c1 := rfl

/-- The high machine lane is limb `2` of the represented field element. -/
@[simp] theorem limb2_toE (x : EW) : x.toE.limb 2 = K.ofLane x.c2 := rfl

/-- A machine word represents a base-field element exactly when both high lanes vanish. -/
theorem isInK_toE_iff (x : EW) : IsInK x.toE ↔ x.c1 = 0 ∧ x.c2 = 0 := by
  simp only [IsInK, limb1_toE, limb2_toE, ← ofLane_zero, ofLane_injective.eq_iff]

/-- The native boolean equality compares the represented field elements. -/
theorem beq_iff_toE {a b : EW} : (a == b) = true ↔ a.toE = b.toE := by
  rw [beq_iff_eq, toE_inj]

/-- Scaling all three limbs is multiplication by a base-field element. -/
theorem toE_scale (k : UInt64) (x : EW) : (EW.scale k x).toE = ofK (K.ofLane k) * x.toE := by
  have h (z : UInt64) : K.ofLane (kmul k z) = K.ofLane k * K.ofLane z := rfl
  simp only [EW.scale, EW.toE, ofK_eq_ofLimbs, mul_limbs, h, zero_mul, add_zero]

/-- The optimized square computes the square in `E`. -/
theorem toE_square (x : EW) : x.square.toE = x.toE * x.toE := by
  rw [EW.square_eq, toE_mul]

/-- `k` applications of the optimized square compute the `2^k`-th power. -/
theorem toE_sqIter (k : ℕ) (x : EW) : (EW.sqIter k x).toE = x.toE ^ 2 ^ k := by
  induction k generalizing x with
  | zero => simp [EW.sqIter]
  | succ k ih => rw [EW.sqIter, ih, toE_square, ← sq, ← pow_mul, pow_succ']

/-- Applying the base-field shift to each lane multiplies by `x`. -/
theorem toE_timesX (p : EW) : p.timesX.toE = ofK g * p.toE := by
  simp only [EW.timesX, EW.toE, ofLane_mulX, ofK_eq_ofLimbs, mul_limbs, zero_mul, add_zero]

/-- Rotating and folding the lanes multiplies by the adjoined root `y`. -/
theorem toE_timesY (p : EW) : p.timesY.toE = p.toE * y := by
  simp only [EW.timesY, EW.toE, ofLane_xor, y, mul_limbs, mul_one, mul_zero, add_zero, zero_add]

end NativeVm.Equiv.EW
