/-
  Rv64mcFaithful.ProofF.Multilinear.EqKernel.InnerModel

  **The Model's side of one step of a plain pass** (`InnerGoal`): the step's list update (`step_plain`), the four
  class sums of `clmul_low` under names (`clZ0` .. `clZ3`), and the bit facts the
  inlined reduction needs.

  ## Main definitions

  * `clZ0`, `clZ1`, `clZ2`, `clZ3`

  ## Main results

  * `step_plain`, `step_limbs_h`, `step_limbs_v`, `clmulLow_cls`
-/

import Rv64mcFaithful.ProofF.Multilinear.EqKernel.Common
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Mathlib.Tactic.IntervalCases

namespace Rv64mc.ProofF.Multilinear.EqKernel

open RiscvZkvm.Rv64 LeanVM.Parameters Rv64mc.ProofF.Shared Rv64mc.Spec.Field
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-! ## The step -/

/-- **A step**: `out[j + half] = v · r`, then `out[j] = v + v · r`. -/
theorem step_plain (r : E) (u half j : Nat) (xs : List E) (hj : j < xs.length) :
    Model.eqKernelStep (Model.Scaler.new r u) half xs j =
      (xs.set (j + half) (xs[j] * r)).set j (xs[j] + xs[j] * r) := by
  simp only [Model.eqKernelStep, Model.Scaler.mul_new, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some]

/-- `v · s` as the code's product of `s`'s limbs by `v`'s. -/
theorem step_limbs_h (v s : E) : Model.limbs (v * s) =
    Model.eMul ((Model.limbs s).1, (Model.limbs s).2) ((Model.limbs v).1, (Model.limbs v).2) := by
  rw [Prod.mk.eta, Prod.mk.eta, Model.eMul_eq, mul_comm]

/-- `v + v · s` as the code's words: the product's plus `v`'s. -/
theorem step_limbs_v (v s : E) : Model.limbs (v + v * s) =
    ((Model.limbs (v * s)).1 ^^^ (Model.limbs v).1, (Model.limbs (v * s)).2 ^^^ (Model.limbs v).2) := by
  rw [← Model.eAdd_eq, Model.eAdd, BitVec.xor_comm (Model.limbs v).1, BitVec.xor_comm (Model.limbs v).2]

/-! ## The inlined product's words -/

/-- Class `0` of `clmul_low` (bits `u % 4 = 0` of the product), unmasked. -/
def clZ0 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x2222222222222222#64)

/-- Class `1` of `clmul_low`, unmasked. -/
def clZ1 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x4444444444444444#64)

/-- Class `2` of `clmul_low`, unmasked. -/
def clZ2 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x1111111111111111#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x8888888888888888#64)

/-- Class `3` of `clmul_low`, unmasked. -/
def clZ3 (a b : BitVec 64) : BitVec 64 :=
  (a &&& 0x1111111111111111#64) * (b &&& 0x8888888888888888#64) ^^^
    (a &&& 0x2222222222222222#64) * (b &&& 0x4444444444444444#64) ^^^
    (a &&& 0x4444444444444444#64) * (b &&& 0x2222222222222222#64) ^^^
    (a &&& 0x8888888888888888#64) * (b &&& 0x1111111111111111#64)

/-- `clmul_low` from its class sums. -/
theorem clmulLow_cls (a b : BitVec 64) :
    Model.clmulLow a b = clZ0 a b &&& 0x1111111111111111#64 ||| clZ1 a b &&& 0x2222222222222222#64 |||
      clZ2 a b &&& 0x4444444444444444#64 ||| clZ3 a b &&& 0x8888888888888888#64 := by
  simp only [Model.clmulLow, classMask_0, classMask_1, classMask_2, classMask_3, clZ0, clZ1, clZ2, clZ3]

theorem clmulLow_comm (a b : BitVec 64) : Model.clmulLow a b = Model.clmulLow b a := by
  simp only [Model.clmulLow]
  ac_rfl

theorem and_shr63 (x : BitVec 64) {m : BitVec 64} (hm : m >>> 63 = 0#64) : (x &&& m) >>> 63 = 0#64 := by
  rw [BitVec.ushiftRight_and_distrib, hm, BitVec.and_zero]

/-- **The top bit of `clmul_low`** is its fourth class's: the code computes it from that class alone. -/
theorem clmulLow_shr63 (a b : BitVec 64) : Model.clmulLow a b >>> 63 = (clZ3 a b &&& 0x8888888888888888#64) >>> 63 := by
  simp only [clmulLow_cls, BitVec.ushiftRight_or_distrib,
    and_shr63 _ (show (0x1111111111111111#64 : BitVec 64) >>> 63 = 0#64 by decide),
    and_shr63 _ (show (0x2222222222222222#64 : BitVec 64) >>> 63 = 0#64 by decide),
    and_shr63 _ (show (0x4444444444444444#64 : BitVec 64) >>> 63 = 0#64 by decide), BitVec.zero_or]

/-- **The top bit of a reversal** is its third stage's bit 62, as the code computes it. -/
theorem reverse_shr63 (x : BitVec 64) : x.reverse >>> 63 =
    (swapBits 2 0x3333333333333333#64 (swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap x)) &&& 0x5555555555555555#64) <<< 1
      >>> 63 := by
  rw [← reverse_net, swapBits, BitVec.ushiftRight_or_distrib,
    and_shr63 _ (show (0x5555555555555555#64 : BitVec 64) >>> 63 = 0#64 by decide), BitVec.zero_or]

/-- A shift right and back clears the low bit. -/
theorem shr1_shl1 (x : BitVec 64) : x >>> 1 <<< 1 = x &&& 0xfffffffffffffffe#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

/-- Clearing the low bit keeps the top one. -/
theorem shr1_shl1_shr63 (x : BitVec 64) : x >>> 1 <<< 1 >>> 63 = x >>> 63 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;> simp

end Rv64mc.ProofF.Multilinear.EqKernel
