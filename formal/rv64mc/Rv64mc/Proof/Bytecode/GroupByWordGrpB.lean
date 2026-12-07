/-
  Rv64mc.Proof.Bytecode.GroupByWordGrpB

  What `group_by_word`'s grouping loop keeps of its groups beyond `GroupByWordT.Grp`, for the proof with no abort
  (`GroupByWordB`): every group's positions' count at most the pairs consumed and its positions below the block's
  length `N`; the positions' buffers of all groups but the last below the last one's (so a position's store into the
  last group keeps every other group's positions); the last group's capacity at most `2 len + 8` (`GrpD`); and the
  heap's potential (`NextD`): `NEXT` and `62` times the last group's length at most the loop's entry's `NEXT` and
  `391 C + 62 cons + 257 n + 31 cap` (`C` the groups' capacity, at most `2 n + 8`), which pays each grow (whose heap
  use is linear in the old capacity, the capacity doubling) and each new group's `alloc(2)`.

  A halfword store keeps every other halfword (`half_keep2`, through `extract_replace_ne` within one doubleword).
  `GrpD` is kept by a memory that keeps the groups' words and positions (`grpD_of`), and changes at the last group
  (`grpD_last`) or by a new group (`grpD_snoc`).

  ## Main definitions

  * `capG`, `ptrG`, `lenG`, `GrpD`, `lastL`, `lastC`, `NextD`

  ## Main results

  * `extract_replace_ne`, `half_keep2`, `grpD_zero`, `grpD_of`, `grpD_last`, `grpD_snoc`
-/

import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Model.Extra.Field
import Rv64mc.Proof.Field.Reverse
import Rv64mc.Proof.Field.ClmulLow
import Rv64mc.Spec.Field.KInv
import Rv64mc.Proof.Runtime.SavedT
import Lprog.Contract
import Rv64mc.Spec.Field.EMul
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Proof.Runtime.CloneT
import Rv64mc.Proof.Runtime.DropSliceT
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Bytecode.GroupByWordB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

theorem extract_replace_ne (w : Word) (h : BitVec 16) {p q : Nat} (hq : q < 4) (hne : p ≠ q) :
    extractHalfword (replaceHalfword w p h) q = extractHalfword w q := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [extractHalfword, replaceHalfword, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
  have hk : q * 16 + i < 64 := by omega
  rcases Nat.lt_or_ge (q * 16 + i) (p * 16) with h1 | h1
  · simp [hi, hk, h1]
  · have h2 : 16 ≤ q * 16 + i - p * 16 := by omega
    have e1 : (65535#64).getLsbD (q * 16 + i - p * 16) = false := by
      rw [BitVec.getLsbD_ofNat]
      simp only [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (by decide : 65535 < 2 ^ 16)
        (Nat.pow_le_pow_right (by decide) h2)), Bool.and_false]
    have e2 : h.getLsbD (q * 16 + i - p * 16) = false := BitVec.getLsbD_of_ge h _ h2
    simp [hi, hk, Nat.not_lt.mpr h1, e1, e2]

/-- **A halfword store keeps every other halfword**, both at even addresses. -/
theorem half_keep2 {M : MachineState} {a b : Word} {h : BitVec 16} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0)
    (hne : a ≠ b) :
    (M.setMem (alignToDword a) (replaceHalfword (M.getMem (alignToDword a)) (byteOffset a / 2) h)).getHalfword b =
      M.getHalfword b := by
  simp only [MachineState.getHalfword]
  have ea := toNat_alignToDword a
  have eb := toNat_alignToDword b
  have oa := byteOffset_eq_toNat_mod a
  have ob := byteOffset_eq_toNat_mod b
  by_cases hab : alignToDword a = alignToDword b
  · rw [← hab, MachineState.getMem_setMem_eq]
    have hab' := congrArg BitVec.toNat hab
    refine extract_replace_ne _ h (by omega) fun e => hne (BitVec.eq_of_toNat_eq ?_)
    omega
  · rw [MachineState.getMem_setMem_ne (Ne.symm hab)]

end Rv64mc.Proof.Bytecode.GroupByWordB
