module

public import NativeRustcX64.SphincsVerify.Layers.Glue
public import NativeRustcX64.SphincsVerify.Basic
public import NativeRustc.Sphincs.SigMem

/-!
# The layers' keys

`idx_lt`: the digest's index is below `2 ^ 30`. `key0_eq`, `key1_eq`, `key2_eq`: the three layers'
keys (`OtsKey.ofIndex`) as the fields the layers' blocks compute from the index's words, for the
heights 5, 5, 20. The 32-bit operations of the blocks (`shr5_toNat`, `and31_toNat`, `shr10_toNat`,
`trunc32_toNat`) and the low bytes of a value as a `u32`'s (`low4_of_toNat`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

theorem digestInt25_lt (b : List UInt8) : (digestInt b 25).toNat < 2 ^ 25 := by
  unfold digestInt
  rw [UInt64.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by native_decide)

theorem digestInt5_lt (b : List UInt8) : (digestInt b 5).toNat < 2 ^ 5 := by
  unfold digestInt
  rw [UInt64.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by native_decide)

/-- **The index** is below `2 ^ 30`: a 25-bit tree and a 5-bit leaf. -/
theorem idx_lt (r : Run) : r.idx.toNat < 2 ^ 30 := by
  unfold Run.idx Run.digest messageDigest digestFields
  simp only
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  have h1 := digestInt25_lt (slice (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msgB) 22 4)
  have h2 := digestInt5_lt (slice (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msgB) 26 1)
  refine Nat.or_lt_two_pow ?_ (by omega)
  simp only [show (5 : UInt64).toNat = 5 from rfl, Nat.shiftLeft_eq, Nat.reduceMod]
  omega

theorem toNat_shr (a : UInt64) (k : Nat) (hk : k < 64) :
    (a >>> (k.toUInt64)).toNat = a.toNat / 2 ^ k := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]

theorem key0_eq (idx : UInt64) :
    OtsKey.ofIndex 0 idx = ⟨0, idx >>> 5, (idx &&& 31).toUInt32⟩ := by
  have h : ((1 : UInt64) <<< (5 : Nat).toUInt64) - 1 = 31 := by native_decide
  simp only [OtsKey.ofIndex, layerHeights, List.getD_cons_zero, List.take_zero, List.sum_nil,
    Nat.toUInt64_eq, h]
  rfl

theorem key1_eq (idx : UInt64) :
    OtsKey.ofIndex 1 idx = ⟨1, (idx >>> 5) >>> 5, ((idx >>> 5) &&& 31).toUInt32⟩ := by
  have h : ((1 : UInt64) <<< (5 : Nat).toUInt64) - 1 = 31 := by native_decide
  simp only [OtsKey.ofIndex, layerHeights, List.getD_cons_succ, List.getD_cons_zero,
    List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.toUInt64_eq, h]
  rfl

theorem key2_eq (idx : UInt64) :
    OtsKey.ofIndex 2 idx =
      ⟨2, (idx >>> 10) >>> 20, ((idx >>> 10) &&& 1048575).toUInt32⟩ := by
  have h : ((1 : UInt64) <<< (20 : Nat).toUInt64) - 1 = 1048575 := by native_decide
  simp only [OtsKey.ofIndex, layerHeights, List.getD_cons_succ, List.getD_cons_zero,
    List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.toUInt64_eq, h]
  rfl

/-! ## The 32-bit operations of the blocks -/

theorem shr5_toNat (x : BitVec 64) :
    (BinOp.apply .shr .W32 x (BitVec.ofNat 64 5)).toNat = x.toNat % 2 ^ 32 / 2 ^ 5 := by
  simp [BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

theorem shr10_toNat (x : BitVec 64) :
    (BinOp.apply .shr .W32 x (BitVec.ofNat 64 10)).toNat = x.toNat % 2 ^ 32 / 2 ^ 10 := by
  simp [BinOp.apply, ext, low, shiftCount, shiftMask, Width.bits, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

theorem and31_toNat (x : BitVec 64) :
    (BinOp.apply .and .W32 x (BitVec.ofNat 64 31)).toNat = x.toNat % 2 ^ 32 % 32 := by
  simp [BinOp.apply, ext, low, Width.bits, BitVec.toNat_and]
  have := Nat.and_two_pow_sub_one_eq_mod (x.toNat % 4294967296 % 18446744073709551616) 5
  norm_num at this
  rw [this]

theorem trunc32_toNat (x : BitVec 64) :
    (UnOp.apply .trunc .W32 x).toNat = x.toNat % 2 ^ 32 := by
  simp [UnOp.apply, ext, low, Width.bits]
  omega

/-- The low four bytes of a value are the little-endian bytes of the `u32` of its low 32 bits. -/
theorem low4_of_toNat (x : BitVec 64) (y : UInt32) (h : y.toNat = x.toNat % 2 ^ 32) :
    Low4 x (le32 y) := by
  refine ⟨by simp [le32, be32], fun t ht ↦ ?_⟩
  apply UInt8.toNat_inj.mp
  interval_cases t <;>
    simp [le32, be32, Sym.byteOf, UInt32.toNat_toUInt8, UInt32.toNat_shiftRight,
      Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat', h] <;> omega

end

end NativeRustcX64.SphincsVerifyProof.Layers
