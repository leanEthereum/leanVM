/-
  Rv64mc.Proof.Bytecode.GroupByWordB

  Halfwords in doublewords, for the proof of `group_by_word` (`Proof/BytecodeNew/Group/`): a halfword at an even
  address as its two bytes (`half_bytes`, `half_bytes_w`), a halfword stored and read back (`half_store2`,
  `extract_replace_same`), and the store through the `u16`'s zero extension (`trunc_zext`).

  ## Main results

  * `half_bytes_w`, `half_bytes`, `extract_replace_same`, `half_store2`, `trunc_zext`
-/

import Rv64mc.Proof.Bytecode.GroupByWordGrpB
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Model.Extra.Field
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow
import Rv64mc.Spec.Field.KInv
import Rv64mc.Proof.Runtime.SavedT
import Lprog.Contract
import Rv64mc.Spec.Field.EMul
import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Proof.Runtime.DropSliceT
import Rv64mc.Proof.Transcript.Bytes
import Rv64mc.Proof.Bytecode.CountingSortPairsB
import Rv64mc.Model.Bytecode

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

theorem half_bytes_w (w : Word) (p : Nat) :
    extractHalfword w p = extractByte w (2 * p + 1) ++ extractByte w (2 * p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extractHalfword, extractByte, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [hi, h8]; congr 1; omega
  · have h88 : i - 8 < 8 := by omega
    simp [hi, h8, h88]; congr 1; omega

/-- A halfword at an even address, as its two bytes. -/
theorem half_bytes {s : MachineState} {a : Word} (ha : a.toNat % 2 = 0) (ha1 : a.toNat + 1 < 2 ^ 64) :
    s.getHalfword a = s.getByte (a + 1#64) ++ s.getByte a := by
  have e1 : (a + 1#64).toNat = a.toNat + 1 := by rw [BitVec.toNat_add]; simp; omega
  have hal : alignToDword (a + 1#64) = alignToDword a := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_alignToDword, toNat_alignToDword, e1]; omega
  simp only [MachineState.getHalfword, MachineState.getByte, hal, byteOffset_eq_toNat_mod, e1]
  rw [half_bytes_w]
  congr 2 <;> omega

theorem extract_replace_same (w : Word) (h : BitVec 16) {q : Nat} (hq : q < 4) :
    extractHalfword (replaceHalfword w q h) q = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extractHalfword, replaceHalfword, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  have hk : q * 16 + i < 64 := by omega
  have e0 : q * 16 + i - q * 16 = i := by omega
  have e1 : (65535#64).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat, show (65535 : Nat) = 2 ^ 16 - 1 by rfl, Nat.testBit_two_pow_sub_one]
    simp; omega
  simp [hi, hk, e0, e1, show i < 64 by omega]

/-- A halfword stored at `a`, read back. -/
theorem half_store2 {M : MachineState} {a : Word} {h : BitVec 16} :
    (M.setMem (alignToDword a) (replaceHalfword (M.getMem (alignToDword a)) (byteOffset a / 2) h)).getHalfword a =
      h := by
  simp only [MachineState.getHalfword, MachineState.getMem_setMem_eq]
  have := byteOffset_eq_toNat_mod a
  exact extract_replace_same _ h (by omega)

/-- A halfword's store as the code makes it: through the `u16`'s zero extension. -/
theorem trunc_zext (h : BitVec 16) : BitVec.truncate 16 (BitVec.zeroExtend 64 h) = h := by
  simp only [BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

end Rv64mc.Proof.Bytecode.GroupByWordB
