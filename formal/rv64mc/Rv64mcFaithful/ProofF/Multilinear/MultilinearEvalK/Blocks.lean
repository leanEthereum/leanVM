/-
  Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK.Blocks

  **The value `multilinear_eval::<K>` computes, on limbs.** With the table `[K(k0), K(k1)]` and the point `[r]`, the
  Model's one pass gives `K(k0) + (K(k0) + K(k1)) r` (`mle_eq`), whose limbs are `mleK`: `k0` plus the product of
  `(k0 ^^^ k1, 0)` by `r`. The image inlines that product as `E::mul` with a zero second limb: two carry-less
  products, `d r0` and `d (r0 ^^^ r1)` with `d = k0 ^^^ k1` (`clmulLow_zero_left` drops the third), each as `clmul_low`
  of the operands and of their bit reversals (`mleK_eq`).

  ## Main definitions

  * `mleK`

  ## Main results

  * `limbs_eNew`, `mle_eq`, `limbs_mle`, `clmulLow_zero_left`, `clmulLow_comm`, `mleK_eq`, `shr64`
-/

import Rv64mcFaithful.ProofF.Multilinear.MultilinearEvalK.Defs
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Multilinear.MultilinearEvalK

open Rv64mc.Spec.Field Rv64mc.ProofF.Shared LeanVM.Parameters

/-- `K(k0) + (K(k0) + K(k1)) (r0, r1)`, on limbs. -/
def mleK (k0 k1 r0 r1 : BitVec 64) : Model.Limbs :=
  Model.eAdd (k0, 0#64) (Model.eMul (k0 ^^^ k1, 0#64) (r0, r1))

theorem limbs_eNew (k : BitVec 64) : Model.limbs (Model.eNew k) = (k, 0#64) := by
  rw [Model.eNew, Model.ofK_eq_ofLimbs, Model.limbs_ofLimbs, BF64.toBitVec_ofBitVec]
  rfl

/-- **The Model's value**: one pass over two entries. -/
theorem mle_eq (k0 k1 : BitVec 64) (r : E) :
    Model.multilinearEvalRust [Model.eNew k0, Model.eNew k1] [r] =
      some (Model.eNew k0 + (Model.eNew k0 + Model.eNew k1) * r) := by
  simp [Model.multilinearEvalRust, Model.mlePass, Model.mleStep]

theorem limbs_mle (k0 k1 r0 r1 : BitVec 64) :
    Model.limbs (Model.eNew k0 + (Model.eNew k0 + Model.eNew k1) * Model.ofLimbsW (r0, r1)) = mleK k0 k1 r0 r1 := by
  rw [← Model.eAdd_eq, ← Model.eMul_eq, ← Model.eAdd_eq, limbs_eNew, limbs_eNew, Model.limbs_ofLimbsW]
  simp [mleK, Model.eAdd]

theorem clmulLow_zero_left (b : BitVec 64) : Model.clmulLow 0#64 b = 0#64 := by
  simp [Model.clmulLow]

theorem reverse_zero : (0#64).reverse = 0#64 := by decide +kernel

theorem clmulLow_comm (a b : BitVec 64) : Model.clmulLow a b = Model.clmulLow b a := by
  simp only [Model.clmulLow]
  ac_rfl

/-- **`mleK` on the code's words**: the low words `clmul_low` of the operands, the high words `clmul_low` of their
reversals, reversed and shifted, each product's operands in the code's order (`r0` or `r0 ^^^ r1` first). -/
theorem mleK_eq (k0 k1 r0 r1 : BitVec 64) :
    mleK k0 k1 r0 r1 =
      (k0 ^^^ reduce64 (Model.clmulLow r0 (k0 ^^^ k1))
          ((Model.clmulLow r0.reverse (k0 ^^^ k1).reverse).reverse >>> 1),
        reduce64 (Model.clmulLow (r0 ^^^ r1) (k0 ^^^ k1) ^^^ Model.clmulLow r0 (k0 ^^^ k1))
          ((Model.clmulLow (r0 ^^^ r1).reverse (k0 ^^^ k1).reverse).reverse >>> 1 ^^^
            (Model.clmulLow r0.reverse (k0 ^^^ k1).reverse).reverse >>> 1)) := by
  simp only [mleK, eMul_eq_halves, Model.eAdd, Model.clmul, lo128_join, hi128_join, clmulLow_zero_left,
    reverse_zero, BitVec.zero_ushiftRight, BitVec.zero_shiftLeft, BitVec.xor_zero, BitVec.zero_xor, BitVec.or_zero]
  rw [clmulLow_comm (k0 ^^^ k1) r0, clmulLow_comm (k0 ^^^ k1).reverse r0.reverse, clmulLow_comm (k0 ^^^ k1),
    clmulLow_comm (k0 ^^^ k1).reverse]

/-- A right shift by the width. -/
theorem shr64 (x : BitVec 64) : x >>> 64 = 0#64 := BitVec.ushiftRight_eq_zero (by decide)

end Rv64mc.ProofF.Multilinear.MultilinearEvalK
