/-
  Rv64mc.Proof.Transcript.GrindMask

  `Transcript::grind_check` keeps its contract (`Spec.Transcript.GrindCheck.spec`), from the contracts of `next`
  and `Sponge::absorb_nonce`. No bits: `Ok` at once. Otherwise the nonce is read (an `Err` passes its error on),
  absorbed and permuted, and in checked mode the proof of work is masked by `powMask` (the code's branchless
  `bits < 64` choice, `mask_eq`).
-/

import Rv64mc.Proof.Transcript.Common
import Rv64mc.Tactic.Sym

namespace Rv64mc.Proof.Transcript.GrindCheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript
open Rv64mc.Proof.Transcript

/-- **The mask the code computes**: all ones below `bits`, or everywhere from `64` bits on. -/
theorem mask_eq (b : Word) :
    (0#64 - BinOp.ult.eval b 64#64 &&& 18446744073709551615#64 <<< (b &&& 63#64).toNat ^^^
      18446744073709551615#64) = Model.powMask b.toNat := by
  by_cases hb : b.toNat < 64
  · have hu : BitVec.ult b 64#64 = true := by rw [BitVec.ult_iff_lt, BitVec.lt_def]; simpa using hb
    have hk : (b &&& 63#64).toNat = b.toNat := by
      rw [BitVec.toNat_and]; simp only [BitVec.toNat_ofNat]
      rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
    simp only [BinOp.eval, hu, ↓reduceIte, hk, Model.powMask, hb]
    generalize b.toNat = k at hb ⊢
    interval_cases k <;> decide
  · have hu : BitVec.ult b 64#64 = false := by
      rw [Bool.eq_false_iff, ne_eq, BitVec.ult_iff_lt, BitVec.lt_def]; simp; omega
    simp only [BinOp.eval, hu, Bool.false_eq_true, ↓reduceIte, Model.powMask, hb]
    simp

end Rv64mc.Proof.Transcript.GrindCheck
