/-
  Rv64mcFaithful.ProofF.Keccak.Open.ModelLane

  **A lane's scale as `keccak::open` computes it** (`LaneGoal`): `S[seg] * T[slot]` with `clmul` inlined as three
  carry-less products, each `clmul_low` of the operands and of their bit reversals. `lane_c0` and `lane_c1` state the
  code's two words, over the slot weight's limbs `b0`, `b1` (the register operand) and the segment weight's `a0`,
  `a1` (whose pieces the frame holds), as the Model's `eMul`.

  ## Main results

  * `lane_c0`, `lane_c1`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.ModelProd
import Rv64mcFaithful.ProofF.Keccak.Open.ModelCl

namespace Rv64mc.ProofF.Keccak.Open

open Rv64mc.Spec.Field Rv64mc.ProofF.Shared

set_option maxRecDepth 20000 in
/-- **The scale's low limb**: the low and high products and the reduction of their high halves. -/
theorem lane_c0 (a0 a1 b0 b1 HR LR CH CL : BitVec 64) (hH : HR = (Model.clmulLow b1.reverse a1.reverse).reverse)
    (hL : LR = (Model.clmulLow b0.reverse a0.reverse).reverse >>> 1) (hCH : CH = Model.clmulLow b1 a1)
    (hCL : CL = Model.clmulLow b0 a0) :
    ((HR >>> 1 ^^^ LR) >>> 60 ^^^ (HR >>> 1 ^^^ LR) >>> 61 ^^^ (HR >>> 1 ^^^ LR)) <<< 1 ^^^ (CH ^^^ CL) ^^^
      (((HR >>> 1 ^^^ LR) >>> 60 ^^^ (HR >>> 1 ^^^ LR) >>> 61 ^^^ (HR >>> 1 ^^^ LR)) <<< 3 ^^^
        ((HR >>> 1 ^^^ LR) >>> 60 ^^^ (HR >>> 1 ^^^ LR) >>> 61 ^^^ (HR >>> 1 ^^^ LR)) <<< 4) ^^^
      ((HR >>> 1 ^^^ LR) >>> 60 ^^^ (HR >>> 1 ^^^ LR) >>> 61 ^^^ (HR >>> 1 ^^^ LR)) =
      (Model.eMul (a0, a1) (b0, b1)).1 := by
  subst hH hL hCH hCL
  rw [eMul_eq_halves]
  simp only [Model.clmul, lo128_join, hi128_join]
  rw [clmulLow_comm a0 b0, clmulLow_comm a1 b1, clmulLow_comm a0.reverse b0.reverse,
    clmulLow_comm a1.reverse b1.reverse]
  field_norm
  simp only [shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), BitVec.zero_shiftLeft, BitVec.xor_zero,
    BitVec.zero_xor]
  ac_rfl

/-- The fourth class's top bit is `clmul_low`'s. -/
theorem clZ3_shr63 (a b : BitVec 64) :
    (clZ3 a b &&& 0x8888888888888888#64) >>> 63 = Model.clmulLow a b >>> 63 := by
  rw [clmulLow_shr63, clZ3]
  ac_rfl

set_option maxRecDepth 20000 in
/-- **The scale's high limb**: the middle and high products and the reduction of the high halves, the high
product's reversed one's low bit from its fourth class and its top bit from its network's third stage. -/
theorem lane_c1 (a0 a1 b0 b1 HR LR MR Z3 N3 CH CL CM : BitVec 64)
    (hH : HR = (Model.clmulLow b1.reverse a1.reverse).reverse)
    (hL : LR = (Model.clmulLow b0.reverse a0.reverse).reverse >>> 1)
    (hM : MR = (Model.clmulLow (b1 ^^^ b0).reverse (a0 ^^^ a1).reverse).reverse)
    (hZ : Z3 = (clZ3 b1 a1 &&& 0x8888888888888888#64))
    (hN : N3 = swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64
      (bswap (Model.clmulLow b1.reverse a1.reverse))))
    (hCH : CH = Model.clmulLow b1 a1) (hCL : CL = Model.clmulLow b0 a0)
    (hCM : CM = Model.clmulLow (b1 ^^^ b0) (a0 ^^^ a1)) :
    (((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 61 ^^^
      (N3 &&& 6148914691236517205#64) <<< 1 >>> 63 ^^^
      (((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 60 ^^^
        ((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)))) <<< 1 ^^^
      (CH <<< 1 ^^^ CM ^^^ (CH ^^^ CL)) ^^^
      ((((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 61 ^^^
        (N3 &&& 6148914691236517205#64) <<< 1 >>> 63 ^^^
        (((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 60 ^^^
          ((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)))) <<< 3 ^^^
      (((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 61 ^^^
        (N3 &&& 6148914691236517205#64) <<< 1 >>> 63 ^^^
        (((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 60 ^^^
          ((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)))) <<< 4) ^^^
      (((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 61 ^^^
        (N3 &&& 6148914691236517205#64) <<< 1 >>> 63 ^^^
        (((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)) >>> 60 ^^^
          ((HR &&& 18446744073709551614#64 ||| Z3 >>> 63) ^^^ MR >>> 1 ^^^ (HR >>> 1 ^^^ LR)))) =
      (Model.eMul (a0, a1) (b0, b1)).2 := by
  subst hH hL hM hZ hN hCH hCL hCM
  rw [clZ3_shr63, ← reverse_shr63, ← shr1_shl1]
  rw [eMul_eq_halves]
  simp only [Model.clmul, lo128_join, hi128_join]
  rw [clmulLow_comm a0 b0, clmulLow_comm a1 b1, clmulLow_comm a0.reverse b0.reverse,
    clmulLow_comm a1.reverse b1.reverse, clmulLow_comm (a0 ^^^ a1), clmulLow_comm (a0 ^^^ a1).reverse,
    BitVec.xor_comm b0 b1]
  field_norm
  simp only [shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), shr1_shl1_shr63, BitVec.zero_shiftLeft,
    BitVec.xor_zero, BitVec.zero_xor]
  ac_rfl

end Rv64mc.ProofF.Keccak.Open
