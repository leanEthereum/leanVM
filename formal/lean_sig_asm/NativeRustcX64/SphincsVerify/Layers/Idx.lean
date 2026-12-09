module

public import NativeRustcX64.SphincsVerify.Layers.Bytes

/-!
# The index and the layers' keys

`idx_lt`: the digest's index is below `2 ^ 26`. `key0_eq`, `key1_eq`, `key2_eq`: the three layers'
keys (`OtsKey.ofIndex`) as the fields the layers' blocks compute from the index's words.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs

public section

theorem digestInt18_lt (b : List UInt8) : (digestInt b 18).toNat < 2 ^ 18 := by
  unfold digestInt
  rw [UInt64.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem digestInt8_lt (b : List UInt8) : (digestInt b 8).toNat < 2 ^ 8 := by
  unfold digestInt
  rw [UInt64.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem idx_lt (r : Run) : r.idx.toNat < 2 ^ 26 := by
  unfold Run.idx Run.digest messageDigest digestFields
  simp only
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  have h1 := digestInt18_lt (slice (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msgB) 35 3)
  have h2 := digestInt8_lt (slice (hMsg r.sig.randomizer r.pk.pkSeed r.pk.root r.msgB) 38 1)
  refine Nat.or_lt_two_pow ?_ (by omega)
  simp only [show (8 : UInt64).toNat = 8 from rfl, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
  omega

theorem key0_eq (idx : UInt64) : OtsKey.ofIndex 0 idx = ⟨0, idx >>> 8, (idx &&& 255).toUInt32⟩ := by
  have h : ((1 : UInt64) <<< (8 : Nat).toUInt64) - 1 = 255 := by decide
  simp only [OtsKey.ofIndex, layerHeights, List.getD_cons_zero, List.take_zero, List.sum_nil,
    Nat.toUInt64_eq, h]
  rfl

theorem key1_eq (idx : UInt64) :
    OtsKey.ofIndex 1 idx = ⟨1, (idx >>> 8) >>> 8, ((idx >>> 8) &&& 255).toUInt32⟩ := by
  have h : ((1 : UInt64) <<< (8 : Nat).toUInt64) - 1 = 255 := by decide
  simp only [OtsKey.ofIndex, layerHeights, List.getD_cons_succ, List.getD_cons_zero,
    List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.toUInt64_eq, h]
  rfl

theorem key2_eq (idx : UInt64) :
    OtsKey.ofIndex 2 idx = ⟨2, (idx >>> 16) >>> 10, ((idx >>> 16) &&& 1023).toUInt32⟩ := by
  have h : ((1 : UInt64) <<< (10 : Nat).toUInt64) - 1 = 1023 := by decide
  simp only [OtsKey.ofIndex, layerHeights, List.getD_cons_succ, List.getD_cons_zero,
    List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, Nat.toUInt64_eq, h]
  rfl

end

end NativeRustcX64.SphincsVerifyProof.Layers
