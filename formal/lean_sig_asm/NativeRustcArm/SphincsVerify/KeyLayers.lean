module

public import NativeRustcArm.SphincsVerify.ForsKey.Idx

/-!
# The second and third layers' keys from the index words

`key1_tree`, `key1_leaf`, `key2_tree`, `key2_leaf`: the keys of layers `1` and `2` from the words
`r.w8` and `r.w0` the layer blocks read.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs

public section

-- The bit lemmas are given to every case split; each case uses some.
set_option linter.unusedSimpArgs false

theorem tb1023 (i : Nat) : (1023#64).getLsbD i = (decide (i < 10) && decide (i < 64)) := by
  rw [BitVec.getLsbD_ofNat, show (1023 : Nat) = 2 ^ 10 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [Bool.and_comm]

theorem tb3ffff00 (i : Nat) : (67108608#64).getLsbD i =
    (decide (8 ≤ i) && decide (i < 26) && decide (i < 64)) := by
  rcases Nat.lt_or_ge i 64 with h | h
  · interval_cases i <;> decide
  · rw [BitVec.getLsbD_of_ge _ _ h]
    simp [show ¬ i < 64 by omega]

namespace Run

variable (r : Run)

theorem key1_tree : (r.key 1).tree = r.w8 >>> 16 := by
  rw [key, OtsKey.ofIndex, idx_eq]
  simp only [layerHeights, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  unfold w8 w0 top24 leaf0
  generalize r.dg.getD 35 0 = a
  generalize r.dg.getD 36 0 = b
  generalize r.dg.getD 37 0 = c
  generalize r.dg.getD 38 0 = d
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat]
  have s0 : (8 + 0).toUInt64.toBitVec % 64 = 8#64 := by decide
  have s8' : (8#64 % 64) = 8#64 := by decide
  have s16 : (16#64 % 64) = 16#64 := by decide
  rw [s0, s8', s16]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft',
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, tb262143, tb3ffff00,
    BitVec.toNat_ofNat]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

theorem key1_leaf : (r.key 1).leaf = ((r.w8 >>> 8) &&& 255).toUInt32 := by
  rw [key, OtsKey.ofIndex, idx_eq]
  simp only [layerHeights, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  congr 1
  unfold w8 w0 top24 leaf0
  generalize r.dg.getD 35 0 = a
  generalize r.dg.getD 36 0 = b
  generalize r.dg.getD 37 0 = c
  generalize r.dg.getD 38 0 = d
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub, UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat]
  have s0 : (8 + 0).toUInt64.toBitVec % 64 = 8#64 := by decide
  have s8' : (8#64 % 64) = 8#64 := by decide
  have s16 : (16#64 % 64) = 16#64 := by decide
  have e2 : (1#64 <<< (8#64) - 1#64) = 255#64 := by decide
  rw [s0, s8', s16, e2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft',
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, tb255, tb262143,
    tb1023, tb3ffff00, BitVec.toNat_ofNat]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

theorem key2_tree : (r.key 2).tree = 0 := by
  rw [key, OtsKey.ofIndex, idx_eq]
  simp only [layerHeights, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  unfold top24 leaf0
  generalize r.dg.getD 35 0 = a
  generalize r.dg.getD 36 0 = b
  generalize r.dg.getD 37 0 = c
  generalize r.dg.getD 38 0 = d
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub, UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat]
  have s16 : (8 + (8 + 0)).toUInt64.toBitVec % 64 = 16#64 := by decide
  have s10 : (Nat.toUInt64 10).toBitVec % 64 = 10#64 := by decide
  have s8' : (8#64 % 64) = 8#64 := by decide
  have s16' : (16#64 % 64) = 16#64 := by decide
  rw [s16, s10, s8', s16']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft',
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, tb255, tb262143,
    tb1023, tb3ffff00, BitVec.toNat_ofNat]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

theorem key2_leaf : (r.key 2).leaf = ((r.w0 >>> 16) &&& 1023).toUInt32 := by
  rw [key, OtsKey.ofIndex, idx_eq]
  simp only [layerHeights, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
    List.getD_cons_succ, List.getD_cons_zero]
  congr 1
  unfold w0 top24 leaf0
  generalize r.dg.getD 35 0 = a
  generalize r.dg.getD 36 0 = b
  generalize r.dg.getD 37 0 = c
  generalize r.dg.getD 38 0 = d
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub, UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat]
  have s16 : (8 + (8 + 0)).toUInt64.toBitVec % 64 = 16#64 := by decide
  have s8' : (8#64 % 64) = 8#64 := by decide
  have s16' : (16#64 % 64) = 16#64 := by decide
  have e2 : (1#64 <<< ((Nat.toUInt64 10).toBitVec % 64) - 1#64) = 1023#64 := by decide
  rw [s16, s8', s16', e2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft',
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, tb255, tb262143,
    tb1023, tb3ffff00, BitVec.toNat_ofNat]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

end Run

end

end NativeRustcArm.SphincsVerifyProof
