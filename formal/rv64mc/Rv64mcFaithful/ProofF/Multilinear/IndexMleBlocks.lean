/-
  Rv64mcFaithful.ProofF.Multilinear.IndexMleBlocks

  **Block lemmas for `index_mle`**: the faithful image keeps only the first limb of `index_mle`'s running power `g`
  of `GEN`, whose second limb is zero (`GEN`'s is, and `E::square` keeps it so: `eSquare_snd_zero`). So its product
  `c * (1 + g)` takes two carry-less products (`clmul_zero_right` drops the third), and its square of `g` is
  `Model.eSquare` of `(g0, 0)` with the second operand's spreads gone (`eSquare_fst_zero`).

  ## Main results

  * `clmul_zero_right`, `eSquare_snd_zero`, `eSquare_fst_zero`, `eSquare_fst_spread`
  * `limbs_one_add`: `1 + x`'s limbs in the code's order
-/

import Rv64mcFaithful.ProofF.Field.EPowBlocks
import Rv64mc.Model.Extra.Transcript

namespace Rv64mc.ProofF.Multilinear.IndexMleBlocks

open Rv64mc.Spec.Field Rv64mc.ProofF.Shared Rv64mc.ProofF.Field.EPowBlocks LeanVM.Parameters

theorem reverse_zero : (0#64).reverse = 0#64 := by decide +kernel

theorem clmulLow_zero_right (a : BitVec 64) : Model.clmulLow a 0#64 = 0#64 := by
  simp [Model.clmulLow]

/-- **A carry-less product by zero.** -/
theorem clmul_zero_right (a : BitVec 64) : Model.clmul a 0#64 = 0#128 := by
  simp only [Model.clmul, reverse_zero, clmulLow_zero_right]
  decide +kernel

theorem spread_zero : Model.spread 0#64 = 0#128 := by decide +kernel

/-- **A square keeps a zero second limb.** -/
theorem eSquare_snd_zero (a : BitVec 64) : (Model.eSquare (a, 0#64)).2 = 0#64 := by
  simp only [Model.eSquare, spread_zero]
  decide +kernel

theorem sprU_zero : sprU 0#64 = 0#64 := by decide +kernel

/-- **The square of `(g0, 0)`'s first limb**, as `index_mle` computes it. -/
theorem eSquare_fst_zero (g : BitVec 64) : (Model.eSquare (g, 0#64)).1 =
    let H := sprU (g >>> 32 &&& 0xffffffff#64) &&& 0x5555555555555555#64
    let L := sprU (g &&& 0xffffffff#64) &&& 0x5555555555555555#64
    let v := H ^^^ (H >>> 61 ||| H >>> 60)
    L ^^^ v ^^^ v <<< 1 ^^^ v <<< 3 ^^^ v <<< 4 := by
  rw [eSquare_fst]
  simp only [BitVec.zero_ushiftRight, BitVec.zero_and, sprU_zero, BitVec.xor_zero]

/-- **The square of `(g0, 0)`'s first limb** on `spread g0`'s words, with the high word's top-bit term dropped
and its two spill terms joined by `|||` (their bits are disjoint), as the code computes it. -/
theorem eSquare_fst_spread (g : BitVec 64) : (Model.eSquare (g, 0#64)).1 =
    let H := hi128 (Model.spread g)
    let L := lo128 (Model.spread g)
    let v := H ^^^ (H >>> 61 ||| H >>> 60)
    L ^^^ v ^^^ v <<< 1 ^^^ v <<< 3 ^^^ v <<< 4 := by
  simp only [Model.eSquare, spread_zero, BitVec.xor_zero, reduce_eq_reduce64, reduce64, hi_spread, shr63_m5,
    BitVec.zero_xor, or_even]

/-- `1 + x`'s limbs, in the code's order. -/
theorem limbs_one_add (x : E) :
    Model.limbs (1 + x) = ((Model.limbs x).1 ^^^ 1#64, (Model.limbs x).2) := by
  rw [← Model.eAdd_eq, Model.limbs_one]
  simp only [Model.eAdd, Model.eOne, BitVec.zero_xor, Prod.mk.injEq, and_true]
  exact BitVec.xor_comm _ _

/-- **The limbs of a square.** -/
theorem limbs_squareE (x : E) : Model.limbs (Model.squareE x) = Model.eSquare (Model.limbs x) := by
  rw [Model.squareE, Model.limbs_ofLimbsW]

end Rv64mc.ProofF.Multilinear.IndexMleBlocks
