/-
  Rv64mcFaithful.ProofF.Keccak.Open.ModelProd

  **The row's new words as `keccak::open`'s inner loop computes them** (`InnerGoal`): position `z` plus
  `scale * weight`, with `clmul` inlined as three carry-less products, each `clmul_low` of the operands and of their
  bit reversals. `row_c0` and `row_c1` state the code's two words, over the weight's limbs `a0`, `a1`, the scale's
  `b0`, `b1` and the row's `r0`, `r1` (the class masks and the scale's pieces of `b1` as the frame holds them), as the
  Model's `eAdd` of the row and `eMul` of the scale and the weight.

  ## Main results

  * `row_c0`, `row_c1`
-/

import Rv64mcFaithful.ProofF.Keccak.Open.ModelC
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks

namespace Rv64mc.ProofF.Keccak.Open

open Rv64mc.Spec.Field Rv64mc.ProofF.Shared

set_option maxRecDepth 20000 in
/-- **The row's first word**: `r0` plus the product's low word, reduced. -/
theorem row_c0 (a0 a1 b0 b1 r0 : BitVec 64) :
      (r0 ^^^ (Model.clmulLow a1 b1 ^^^ Model.clmulLow a0 b0) ^^^ (((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1) >>> 60 ^^^
      ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse
      >>> 1) >>> 61 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse
      b0.reverse).reverse >>> 1)) <<< 1 ^^^ ((((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^
      (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1) >>> 60 ^^^ ((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1) >>> 61 ^^^
      ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse
      >>> 1)) <<< 3 ^^^ (((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse
      b0.reverse).reverse >>> 1) >>> 60 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^
      (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1) >>> 61 ^^^ ((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)) <<< 4) ^^^
      (((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse
      >>> 1) >>> 60 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse
      b0.reverse).reverse >>> 1) >>> 61 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^
      (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1))) =
      r0 ^^^ (Model.eMul (b0, b1) (a0, a1)).1 := by
  rw [eMul_eq_halves]
  simp only [Model.clmul, lo128_join, hi128_join]
  rw [clmulLow_comm b0 a0, clmulLow_comm b1 a1, clmulLow_comm b0.reverse a0.reverse,
    clmulLow_comm b1.reverse a1.reverse]
  field_norm
  simp only [shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), BitVec.zero_shiftLeft, BitVec.xor_zero,
    BitVec.zero_xor]
  ac_rfl

set_option maxRecDepth 20000 in
/-- **The row's second word**: `r1` plus the product's high word, reduced. -/
theorem row_c1 (a0 a1 b0 b1 r1 m8 m4 m1 m5 p0 p1 p2 p3 : BitVec 64) (e8 : m8 = 0x8888888888888888#64)
    (e4 : m4 = 0x4444444444444444#64) (e1 : m1 = 0x1111111111111111#64) (e5 : m5 = 0x5555555555555555#64)
    (q0 : p0 = b1 &&& 0x1111111111111111#64) (q1 : p1 = b1 &&& 0x2222222222222222#64)
    (q2 : p2 = b1 &&& 0x4444444444444444#64) (q3 : p3 = b1 &&& 0x8888888888888888#64) :
      (r1 ^^^ (Model.clmulLow a1 b1 ^^^ Model.clmulLow a0 b0) ^^^ (Model.clmulLow a1 b1 <<< 1 ^^^ Model.clmulLow
      (a1 ^^^ a0) (b0 ^^^ b1)) ^^^ ((((Model.clmulLow a1.reverse b1.reverse).reverse &&& 18446744073709551614#64
      ||| (((a1 &&& m8) * p0 ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) * p2 ^^^ (a1 &&& m1) *
      p3)) &&& m8) >>> 63) ^^^ (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^
      ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse
      >>> 1)) >>> 61 ^^^ (swapBits 2 (3689348814741910323#64) (swapBits 4 (1085102592571150095#64) (bswap
      (Model.clmulLow a1.reverse b1.reverse))) &&& m5) <<< 1 >>> 63 ^^^ ((((Model.clmulLow a1.reverse
      b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&&
      2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^ (Model.clmulLow (a1 ^^^
      a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1
      ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)) >>> 60 ^^^ (((Model.clmulLow a1.reverse
      b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&&
      2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^ (Model.clmulLow (a1 ^^^
      a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1
      ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)))) <<< 1 ^^^ (((((Model.clmulLow a1.reverse
      b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&&
      2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^ (Model.clmulLow (a1 ^^^
      a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1
      ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)) >>> 61 ^^^ (swapBits 2 (3689348814741910323#64)
      (swapBits 4 (1085102592571150095#64) (bswap (Model.clmulLow a1.reverse b1.reverse))) &&& m5) <<< 1 >>> 63
      ^^^ ((((Model.clmulLow a1.reverse b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0
      ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^
      (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)) >>> 60 ^^^
      (((Model.clmulLow a1.reverse b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^
      (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^
      (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)))) <<< 3 ^^^
      ((((Model.clmulLow a1.reverse b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^
      (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^
      (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)) >>> 61 ^^^ (swapBits
      2 (3689348814741910323#64) (swapBits 4 (1085102592571150095#64) (bswap (Model.clmulLow a1.reverse
      b1.reverse))) &&& m5) <<< 1 >>> 63 ^^^ ((((Model.clmulLow a1.reverse b1.reverse).reverse &&&
      18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) *
      p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^ (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^
      b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow
      a0.reverse b0.reverse).reverse >>> 1)) >>> 60 ^^^ (((Model.clmulLow a1.reverse b1.reverse).reverse &&&
      18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) *
      p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^ (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^
      b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow
      a0.reverse b0.reverse).reverse >>> 1)))) <<< 4) ^^^ ((((Model.clmulLow a1.reverse b1.reverse).reverse &&&
      18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^ (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) *
      p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^ (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^
      b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow
      a0.reverse b0.reverse).reverse >>> 1)) >>> 61 ^^^ (swapBits 2 (3689348814741910323#64) (swapBits 4
      (1085102592571150095#64) (bswap (Model.clmulLow a1.reverse b1.reverse))) &&& m5) <<< 1 >>> 63 ^^^
      ((((Model.clmulLow a1.reverse b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^
      (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^
      (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1)) >>> 60 ^^^
      (((Model.clmulLow a1.reverse b1.reverse).reverse &&& 18446744073709551614#64 ||| (((a1 &&& m8) * p0 ^^^
      (a1 &&& m4) * p1 ^^^ ((a1 &&& 2459565876494606882#64) * p2 ^^^ (a1 &&& m1) * p3)) &&& m8) >>> 63) ^^^
      (Model.clmulLow (a1 ^^^ a0).reverse (b0 ^^^ b1).reverse).reverse >>> 1 ^^^ ((Model.clmulLow a1.reverse
      b1.reverse).reverse >>> 1 ^^^ (Model.clmulLow a0.reverse b0.reverse).reverse >>> 1))))) =
      r1 ^^^ (Model.eMul (b0, b1) (a0, a1)).2 := by
  subst e8 e4 e1 e5 q0 q1 q2 q3
  rw [← clmulLow_shr63, ← reverse_shr63, ← shr1_shl1]
  rw [eMul_eq_halves]
  simp only [Model.clmul, lo128_join, hi128_join]
  rw [clmulLow_comm b0 a0, clmulLow_comm b1 a1, clmulLow_comm b0.reverse a0.reverse,
    clmulLow_comm b1.reverse a1.reverse, clmulLow_comm (b0 ^^^ b1), clmulLow_comm (b0 ^^^ b1).reverse,
    BitVec.xor_comm a0 a1]
  field_norm
  simp only [shr_shr_zero _ (show 64 ≤ 1 + 63 by decide), shr1_shl1_shr63, BitVec.zero_shiftLeft,
    BitVec.xor_zero, BitVec.zero_xor]
  ac_rfl

end Rv64mc.ProofF.Keccak.Open
