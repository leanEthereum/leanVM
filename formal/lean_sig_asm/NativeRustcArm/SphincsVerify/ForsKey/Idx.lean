module

public import NativeRustcArm.SphincsVerify.Basic
public import NativeRustcArm.SphincsVerify.Rev

/-!
# The first layer's key from the index words

The key of layer `0` (the FORS address's) is `r.tree0` and `r.leaf0`: `forsKeyOf r.idx`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs

public section

theorem length_hashBytes' (d : List UInt8) : (Keccak.hashBytes d).length = 32 := by
  rw [Keccak.hashBytes, show LeanVM.Protocol.KeccakHash.digestBytes
      (LeanVM.Protocol.KeccakHash.keccak256 d) = Native.Keccak.wordsBytes
      (LeanVM.Protocol.KeccakHash.keccak256 d).toList from rfl,
    Native.Keccak.Proof.length_wordsBytes]
  simp

theorem slice_three {L : List UInt8} (h : 39 ≤ L.length) :
    slice L 35 3 = [L.getD 35 0, L.getD 36 0, L.getD 37 0] := by
  have h35 : 35 < L.length := by omega
  have h36 : 36 < L.length := by omega
  have h37 : 37 < L.length := by omega
  apply List.ext_getElem (by simp [slice]; omega)
  intro i h1 h2
  have hi : i < 3 := by simpa using h2
  simp only [slice, List.getElem_take, List.getElem_drop]
  interval_cases i <;> simp [List.getD_eq_getElem?_getD, h35, h36, h37]

theorem slice_one {L : List UInt8} (h : 39 ≤ L.length) : slice L 38 1 = [L.getD 38 0] := by
  have h38 : 38 < L.length := by omega
  apply List.ext_getElem (by simp [slice]; omega)
  intro i h1 h2
  have hi : i < 1 := by simpa using h2
  simp only [slice, List.getElem_take, List.getElem_drop]
  interval_cases i
  simp [List.getD_eq_getElem?_getD, h38]

theorem tb255 (i : Nat) : (255#64).getLsbD i = (decide (i < 8) && decide (i < 64)) := by
  rw [BitVec.getLsbD_ofNat, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [Bool.and_comm]
theorem tb262143 (i : Nat) : (262143#64).getLsbD i = (decide (i < 18) && decide (i < 64)) := by
  rw [BitVec.getLsbD_ofNat, show (262143 : Nat) = 2 ^ 18 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [Bool.and_comm]

theorem idx_bits (a b c d : BitVec 8) :
    ((((0#64 <<< (8#64 % 64) ||| a.setWidth 64) <<< (8#64 % 64) ||| b.setWidth 64) <<< (8#64 % 64) ||| c.setWidth 64) &&& (1#64 <<< (18#64 % 64) - 1#64)) <<< (8#64 % 64)
      ||| (0#64 <<< (8#64 % 64) ||| d.setWidth 64) &&& (1#64 <<< (8#64 % 64) - 1#64) =
    (((a.setWidth 64 <<< (16#64 % 64) ||| b.setWidth 64 <<< (8#64 % 64) ||| c.setWidth 64) &&& 262143#64) <<< (8#64 % 64) ||| d.setWidth 64) := by
  have e1 : (1#64 <<< (18#64 % 64) - 1#64) = 262143#64 := by decide
  have e2 : (1#64 <<< (8#64 % 64) - 1#64) = 255#64 := by decide
  have s8 : (8#64 % 64) = 8#64 := by decide
  have s16 : (16#64 % 64) = 16#64 := by decide
  rw [e1, e2, s8, s16]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft', BitVec.getLsbD_setWidth, tb255, tb262143]
  have z : (0#64).getLsbD = fun _ => false := by funext j; simp
  simp only [z, BitVec.toNat_ofNat]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

namespace Run

variable (r : Run)

theorem dg_length : r.dg.length = 64 := by
  unfold dg hMsg
  simp [length_hashBytes']

/-- The index from the digest's bytes `35 .. 38`. -/
theorem idx_eq : r.idx = ((r.top24 &&& 0x3ffff) <<< 8) ||| r.leaf0 := by
  have h : 39 ≤ (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg).length := by
    have := r.dg_length
    unfold dg at this
    omega
  have e18 : (18 : Nat).toUInt64 = 18 := rfl
  have e8 : (8 : Nat).toUInt64 = 8 := rfl
  unfold idx digest messageDigest digestFields top24 leaf0 dg
  simp only [slice_three h, slice_one h]
  simp only [digestInt, List.foldl, e18, e8]
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat, UInt64.toBitVec_sub]
  generalize (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg).getD 35 0 = x35
  generalize (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg).getD 36 0 = x36
  generalize (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg).getD 37 0 = x37
  generalize (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msg).getD 38 0 = x38
  exact idx_bits x35.toBitVec x36.toBitVec x37.toBitVec x38.toBitVec


theorem key0_tree : (r.key 0).tree = r.tree0 := by
  rw [key, OtsKey.ofIndex, idx_eq]
  simp only [layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  unfold tree0 w0 top24 leaf0
  generalize r.dg.getD 35 0 = a
  generalize r.dg.getD 36 0 = b
  generalize r.dg.getD 37 0 = c
  generalize r.dg.getD 38 0 = d
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat]
  have s0 : (Nat.toUInt64 0).toBitVec % 64 = 0#64 := by decide
  have s8 : (Nat.toUInt64 8).toBitVec % 64 = 8#64 := by decide
  have s8' : (8#64 % 64) = 8#64 := by decide
  have s16 : (16#64 % 64) = 16#64 := by decide
  rw [s0, s8, s8', s16]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft',
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, tb262143, BitVec.toNat_ofNat]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

theorem key0_leaf : (r.key 0).leaf = r.leaf0.toUInt32 := by
  rw [key, OtsKey.ofIndex, idx_eq]
  simp only [layerHeights, List.take_zero, List.sum_nil, List.getD_cons_zero]
  congr 1
  unfold leaf0 top24
  generalize r.dg.getD 35 0 = a
  generalize r.dg.getD 36 0 = b
  generalize r.dg.getD 37 0 = c
  generalize r.dg.getD 38 0 = d
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub, UInt8.toBitVec_toUInt64, UInt64.toBitVec_ofNat]
  have s0 : (Nat.toUInt64 0).toBitVec % 64 = 0#64 := by decide
  have s8 : (Nat.toUInt64 8).toBitVec % 64 = 8#64 := by decide
  have s8' : (8#64 % 64) = 8#64 := by decide
  have s16 : (16#64 % 64) = 16#64 := by decide
  have e2 : (1#64 <<< (8#64) - 1#64) = 255#64 := by decide
  rw [s0, s8, s8', s16, e2]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft',
    BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, tb255, tb262143,
    BitVec.toNat_ofNat]
  interval_cases i <;> simp [BitVec.getLsbD_of_ge]

end Run

end

end NativeRustcArm.SphincsVerifyProof
