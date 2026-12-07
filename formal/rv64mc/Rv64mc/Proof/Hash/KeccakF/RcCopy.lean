/-
  Rv64mc.Proof.Hash.KeccakF.RcCopy

  `keccak_f`'s copy of the round constants: the copy read from the bytes `memcpy` copied out of an aligned table
  whose doublewords they are (`rcAt_of_copy`).

  ## Main results

  * `rcAt_of_copy`
-/

import Rv64mc.Tactic.SymT
import Rv64mc.Proof.Hash.KeccakF.Rounds
import Rv64mc.Proof.Hash.KeccakF.Rot

namespace Rv64mc.Proof.Hash.KeccakF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash.KeccakF Rv64mc.Proof.Hash.KeccakFT

/-- The round constants' copy, from the bytes `memcpy` copied out of an aligned table whose doublewords they are. -/
theorem rcAt_of_copy {top src : Word} {N m1 : MachineState} (ht : (top + 0xfffffffffffffe10#64).toNat % 8 = 0)
    (htn : (top + 0xfffffffffffffe10#64).toNat + 192 < 2 ^ 64) (hs : src.toNat % 8 = 0)
    (hsn : src.toNat + 192 < 2 ^ 64)
    (hcopy : ∀ k < 192, m1.getByte (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 k) =
      N.getByte (src + BitVec.ofNat 64 k))
    (hw : ∀ c < 24, N.getMem (src + BitVec.ofNat 64 (8 * c)) = Model.keccakRCRust.getD c 0) : RCAt top m1 := by
  intro c hc
  apply eq_of_forall_extractByte
  intro t htt
  have a1 : (top + 0xfffffffffffffe10#64 + BitVec.ofNat 64 (8 * c)).toNat % 8 = 0 := by
    rw [toNat_add_lt (by omega)]; omega
  have a2 : (src + BitVec.ofNat 64 (8 * c)).toNat % 8 = 0 := by rw [toNat_add_lt (by omega)]; omega
  rw [← getByte_aligned a1 htt, BitVec.add_assoc (top + _), ← BitVec.ofNat_add, hcopy _ (by omega),
    BitVec.ofNat_add, ← BitVec.add_assoc, getByte_aligned a2 htt, hw c hc]

end Rv64mc.Proof.Hash.KeccakF
