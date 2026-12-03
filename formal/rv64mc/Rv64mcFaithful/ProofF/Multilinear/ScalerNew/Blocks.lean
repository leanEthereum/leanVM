/-
  Rv64mcFaithful.ProofF.Multilinear.ScalerNew.Blocks

  **The product by `x` as `Scaler::new` computes it.** The code multiplies a limb by `x` as
  `(v >>ₛ 63) & 0x1b ^ (v << 1)` (`tx0`), and from the second product on reads the sign of `x^k v` off the
  previous limb shifted (`(x^(k-1) v << 1) >>ₛ 63`), since the reduction never touches bit 63 (`tx1`, `tx1'`).
  `ty` is the product by `y` (`ltimesY`) as the limb loop's tail computes it.

  ## Main results

  * `shr63`, `sar63`, `ashr_mask`, `msb_timesX`
  * `tx0`, `tx1`, `tx1'`, `ty`, `ltimesX_iter`
-/

import Rv64mc.Model.Field
import Lprog.Expr

namespace Rv64mc.ProofF.Multilinear.ScalerNew

open Lprog Rv64mc.Model

theorem shr63 (x : BitVec 64) : x >>> 63 = if x.msb then 1#64 else 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.msb_eq_decide]
  have := x.isLt
  split
  · simp_all; omega
  · simp_all

theorem sar63 (x : BitVec 64) : x.sshiftRight 63 = if x.msb then 0xffffffffffffffff#64 else 0#64 := by
  cases hm : x.msb
  · rw [BitVec.sshiftRight_eq_of_msb_false hm, shr63, hm]; rfl
  · rw [BitVec.sshiftRight_eq_of_msb_true hm]
    have h2 : (~~~x).msb = false := by simp [hm]
    rw [shr63, h2]; rfl

/-- The code's reduction mask is the Model's. -/
theorem ashr_mask (x : BitVec 64) :
    BinOp.ashr.eval x 63#64 &&& 27#64 = (0#64 - (x >>> 63)) &&& 0x1B#64 := by
  simp only [BinOp.eval, show (63#64).toNat = 63 from rfl, sar63, shr63]
  split <;> decide

/-- The reduction never reaches bit 63. -/
theorem msb_timesX (v : BitVec 64) : (timesX v).msb = (v <<< 1).msb := by
  unfold timesX
  rw [shr63]
  split <;> simp [BitVec.msb_xor, show (27#64).msb = false from rfl]

/-- **One product by `x`.** -/
theorem tx0 (v : BitVec 64) : BinOp.ashr.eval v 63#64 &&& 27#64 ^^^ v <<< 1 = timesX v := by
  rw [ashr_mask, timesX, BitVec.xor_comm]

theorem mask_shl (v : BitVec 64) :
    BinOp.ashr.eval (v <<< 1) 63#64 &&& 27#64 = (0#64 - (timesX v >>> 63)) &&& 0x1B#64 := by
  rw [ashr_mask, shr63, shr63, msb_timesX]

/-- **The next product by `x`**, its sign read off the previous limb shifted. -/
theorem tx1 (v : BitVec 64) :
    timesX v <<< 1 ^^^ BinOp.ashr.eval (v <<< 1) 63#64 &&& 27#64 = timesX (timesX v) := by
  rw [mask_shl]; conv_rhs => rw [timesX]

theorem tx1' (v : BitVec 64) :
    BinOp.ashr.eval (v <<< 1) 63#64 &&& 27#64 ^^^ timesX v <<< 1 = timesX (timesX v) := by
  rw [BitVec.xor_comm, tx1]

/-- **The product by `y`** of the limb loop's tail: `(c1 << 1 ^ c0) ^ mask(c1)`. -/
theorem ty (c0 c1 : BitVec 64) : c1 <<< 1 ^^^ c0 ^^^ BinOp.ashr.eval c1 63#64 &&& 27#64 = c0 ^^^ timesX c1 := by
  rw [ashr_mask, timesX]; ac_rfl

/-- `x^b` on both limbs. -/
theorem ltimesX_iter (b : ℕ) (q : Limbs) : ltimesX^[b] q = (timesX^[b] q.1, timesX^[b] q.2) := by
  induction b generalizing q with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply, Function.iterate_succ_apply]; rfl

end Rv64mc.ProofF.Multilinear.ScalerNew
