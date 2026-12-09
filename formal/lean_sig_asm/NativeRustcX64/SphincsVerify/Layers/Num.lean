module

public import NativeRustcX64.SphincsVerify.Layers.Eval

/-!
# The numbers of layers 1 and 2's keys

The 32-bit operations the blocks apply to the index's words give the keys' fields
(`tree1_val`, `leaf1_low`, `tree2_zero`, `leaf2_low`), for an index below `2 ^ 26`.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse

public section

theorem toNat_shr (a : UInt64) (k : Nat) (hk : k < 64) : (a >>> (k.toUInt64)).toNat = a.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]

theorem tree1_val (idx : UInt64) (h : idx.toNat < 2 ^ 26) (x : BitVec 64)
    (hx : x = ((idx >>> 8) <<< 8).toBitVec) :
    BinOp.apply .shr .W32 x (BitVec.ofNat 64 16) = ((idx >>> 8) >>> 8).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [shr16_toNat, hx]
  have e1 : ((idx >>> 8) <<< 8).toBitVec.toNat = idx.toNat / 256 * 256 := by
    have := toNat_shr idx 8 (by omega)
    have h2 := UInt64.toNat_shiftLeft (idx >>> 8) 8
    simp only [UInt64.toNat_toBitVec]
    rw [h2]
    simp only [show (8 : UInt64).toNat = 8 from rfl, Nat.reduceMod, Nat.shiftLeft_eq]
    rw [show (idx >>> 8).toNat = idx.toNat / 256 from this]
    omega
  have e2 : ((idx >>> 8) >>> 8).toBitVec.toNat = idx.toNat / 256 / 256 := by
    have := toNat_shr idx 8 (by omega)
    have h3 := toNat_shr (idx >>> 8) 8 (by omega)
    simp only [UInt64.toNat_toBitVec]
    rw [show (idx >>> 8) >>> 8 = (idx >>> 8) >>> (8 : Nat).toUInt64 from rfl, h3]
    rw [show (idx >>> 8).toNat = idx.toNat / 256 from this]
    norm_num
  rw [e1, e2]
  omega

theorem toNat_and255 (a : UInt64) : (a &&& 255).toNat = a.toNat % 256 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 8

theorem toNat_and1023 (a : UInt64) : (a &&& 1023).toNat = a.toNat % 1024 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 10

theorem leaf1_low (idx : UInt64) (x : BitVec 64) (hx : x = (idx >>> 8).toBitVec) :
    Low4 (UnOp.apply (.zext .W8) .W32 x) (leWord32 (((idx >>> 8) &&& 255).toUInt32)) := by
  refine low4_of_toNat _ _ ?_
  rw [zext8_toNat, hx, UInt64.toNat_toUInt32, toNat_and255]
  rfl

theorem tree2_zero (idx : UInt64) (h : idx.toNat < 2 ^ 26) : (idx >>> 16) >>> 10 = 0 := by
  apply UInt64.toNat_inj.mp
  have h1 := toNat_shr idx 16 (by omega)
  have h2 := toNat_shr (idx >>> 16) 10 (by omega)
  rw [show (idx >>> 16) >>> 10 = (idx >>> 16) >>> (10 : Nat).toUInt64 from rfl, h2]
  rw [show (idx >>> 16) = idx >>> (16 : Nat).toUInt64 from rfl] at *
  rw [h1]
  simp
  omega

theorem leaf2_low (idx w : UInt64) (hbits : (w >>> (16 : UInt64)) &&& (1023 : UInt64) =
    (idx >>> (16 : UInt64)) &&& (1023 : UInt64)) (x : BitVec 64) (hx : x = w.toBitVec) :
    Low4 (BinOp.apply .and .W32 (BinOp.apply .shr .W32 x (BitVec.ofNat 64 16)) (BitVec.ofNat 64 1023))
      (leWord32 (((idx >>> (16 : UInt64)) &&& (1023 : UInt64)).toUInt32)) := by
  refine low4_of_toNat _ _ ?_
  have hb := congrArg UInt64.toNat hbits
  rw [toNat_and1023, toNat_and1023] at hb
  have e1 : (w >>> (16 : UInt64)).toNat = w.toNat / 2 ^ 16 := toNat_shr w 16 (by omega)
  have e2 : (idx >>> (16 : UInt64)).toNat = idx.toNat / 2 ^ 16 := toNat_shr idx 16 (by omega)
  rw [e1, e2] at hb
  rw [and1023_toNat, shr16_toNat, hx, UInt64.toNat_toUInt32, toNat_and1023, e2]
  simp only [UInt64.toNat_toBitVec]
  omega

end

end NativeRustcX64.SphincsVerifyProof.Layers
