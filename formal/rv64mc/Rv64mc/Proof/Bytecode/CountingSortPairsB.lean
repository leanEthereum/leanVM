/-
  Rv64mc.Proof.Bytecode.CountingSortPairsB

  Address and memory facts for the proofs of `counting_sort` and `group_by_word` (`Proof/BytecodeNew/`): word `K`
  and `K + 1` of the `starts` block at their offsets (`addrK`, `addrK1`), an aligned address's doubleword
  (`align_self`, `byteOffset_zero`), doublewords and halfwords read from agreeing bytes (`dword_of_bytes`,
  `half_of_dword`), and the halfword the placing loop stores (`extract_replace0`, `half_ext`).

  ## Main results

  * `addrK`, `addrK1`, `align_self`, `byteOffset_zero`, `half_of_dword`, `dword_of_bytes`, `extract_replace0`,
    `half_ext`
-/

import Rv64mc.Proof.Bytecode.StartsB
import Rv64mc.Proof.Runtime.MemsetBytesT
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Runtime.CloneT
import Lprog.Contract

namespace Rv64mc.Proof.Bytecode.CountingSortPairsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime

open Rv64mc.Proof.Bytecode.StartsB

/-- Word `K` of the block at its offset. -/
theorem addrK (S K : Word) : S + K <<< 3 = S + BitVec.ofNat 64 (8 * K.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega

/-- Word `K + 1` of the block at its offset. -/
theorem addrK1 (S K : Word) : S + K <<< 3 + 8#64 = S + BitVec.ofNat 64 (8 * (K.toNat + 1)) := by
  rw [addrK, BitVec.add_assoc, add_ofNat, Nat.mul_succ]

theorem align_self {a : Word} (h : a.toNat % 8 = 0) : alignToDword a = a :=
  BitVec.eq_of_toNat_eq (by rw [toNat_alignToDword]; omega)

theorem byteOffset_zero {a : Word} (h : a.toNat % 8 = 0) : byteOffset a = 0 := by
  rw [byteOffset_eq_toNat_mod]; exact h

/-- Halfwords at two aligned addresses whose doublewords agree. -/
theorem half_of_dword {m M : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : M.getMem a = m.getMem b) : M.getHalfword a = m.getHalfword b := by
  simp only [MachineState.getHalfword, align_self ha, align_self hb, byteOffset_zero ha, byteOffset_zero hb, h]

/-- Doublewords at two aligned addresses whose bytes agree. -/
theorem dword_of_bytes {m M : MachineState} {a b : Word} (ha : a.toNat % 8 = 0) (hb : b.toNat % 8 = 0)
    (h : ∀ k, k < 8 → M.getByte (a + BitVec.ofNat 64 k) = m.getByte (b + BitVec.ofNat 64 k)) :
    M.getMem a = m.getMem b :=
  eq_of_forall_extractByte fun k hk => by rw [← getByte_aligned ha hk, ← getByte_aligned hb hk]; exact h k hk

theorem extract_replace0 (w : Word) (h : BitVec 16) : extractHalfword (replaceHalfword w 0 h) 0 = h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [extractHalfword, replaceHalfword, hi]

/-- The halfword the placing loop stores: the item's, through its sign extension. -/
theorem half_ext (h : BitVec 16) : BitVec.truncate 16 ((UnOp.sext Width.b2).eval (BitVec.zeroExtend 64 h)) = h := by
  simp only [UnOp.eval, Width.bits, BitVec.truncate_eq_setWidth]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_signExtend, hi]
  intro; omega

end Rv64mc.Proof.Bytecode.CountingSortPairsB
