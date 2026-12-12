module

public import NativeRustcArm.SphincsVerify.Basic

/-!
# The layers' keys from the index words

The index is `tree0 << 5 | leaf0` with `tree0` of 23 bits and `leaf0` of 5 (`idx_toNat_eq`). Layer
`l`'s key (`OtsKey.ofIndex l idx`, heights 5, 5, 18) in the numbers of the words the layers' blocks
read: `key_tree_toNat` and `key_leaf_toNat` give its tree and leaf as quotient and remainder of
the index; `key0_toNat`, `key1_toNat` and `key2_toNat` those quotients in `tree0` and `leaf0`.
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs

public section

/-- A value cut to `bits` bits by a mask is its remainder modulo `2 ^ bits`. -/
theorem layer_toNat_and_mask (e : UInt64) {bits : Nat} (hb : bits < 64) :
    (e &&& ((1 <<< bits.toUInt64) - 1)).toNat = e.toNat % 2 ^ bits := by
  have h1 : ((1 : UInt64) <<< bits.toUInt64).toNat = 2 ^ bits := by
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : bits < 2 ^ 64), Nat.mod_eq_of_lt hb]
    simp only [UInt64.reduceToNat, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hb)
  have hle : (1 : UInt64) ≤ 1 <<< bits.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, h1]
    exact Nat.one_le_two_pow
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hle, h1,
    show (1 : UInt64).toNat = 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem layer_toNat_shiftRight (x : UInt64) {n : Nat} (hn : n < 64) :
    (x >>> n.toUInt64).toNat = x.toNat / 2 ^ n := by
  rw [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega), Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]

/-- **A key of the hypertree** in numbers: the tree and the leaf of the index above the layers
below. -/
theorem ofIndex_toNat (layer : Nat) (idx : UInt64) {s h : Nat}
    (hs : (layerHeights.take layer).sum = s) (hh : layerHeights.getD layer 0 = h) (hs64 : s < 64)
    (hh64 : h < 64) : (OtsKey.ofIndex layer idx).tree.toNat = idx.toNat / 2 ^ s / 2 ^ h ∧
      (OtsKey.ofIndex layer idx).leaf.toNat = idx.toNat / 2 ^ s % 2 ^ h % 2 ^ 32 := by
  simp only [OtsKey.ofIndex, hs, hh, layer_toNat_shiftRight _ hh64, layer_toNat_shiftRight _ hs64,
    UInt64.toNat_toUInt32, layer_toNat_and_mask _ hh64, and_self]

namespace Run

variable (r : Run)

theorem tree0_toNat_lt : r.tree0.toNat < 2 ^ 23 := by
  unfold tree0 digestInt
  rw [layer_toNat_and_mask _ (by omega)]
  exact Nat.mod_lt _ (by positivity)

theorem leaf0_toNat_lt : r.leaf0.toNat < 2 ^ 5 := by
  unfold leaf0 digestInt
  rw [layer_toNat_and_mask _ (by omega)]
  exact Nat.mod_lt _ (by positivity)

/-- **The index** as a number: the tree above the leaf's five bits. -/
theorem idx_toNat_eq : r.idx.toNat = r.tree0.toNat * 32 + r.leaf0.toNat := by
  have h1 := r.tree0_toNat_lt
  have h2 := r.leaf0_toNat_lt
  rw [idx_eq, treeHi, UInt64.toNat_or, UInt64.toNat_shiftLeft]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), Nat.or_comm, lor_eq_add (n := 5) (by omega) (Dvd.intro_left _ rfl)]
  omega

/-- The bottom layer's key: the tree `tree0` and the leaf `leaf0`. -/
theorem key0_toNat : (r.key 0).tree.toNat = r.tree0.toNat ∧ (r.key 0).leaf.toNat = r.leaf0.toNat := by
  have h := ofIndex_toNat 0 r.idx (s := 0) (h := 5) rfl rfl (by omega) (by omega)
  have := r.idx_toNat_eq
  have := r.leaf0_toNat_lt
  unfold key
  omega

/-- The middle layer's key: the tree `tree0 / 32` and the leaf `tree0 % 32`. -/
theorem key1_toNat :
    (r.key 1).tree.toNat = r.tree0.toNat / 32 ∧ (r.key 1).leaf.toNat = r.tree0.toNat % 32 := by
  have h := ofIndex_toNat 1 r.idx (s := 5) (h := 5) rfl rfl (by omega) (by omega)
  have := r.idx_toNat_eq
  have := r.leaf0_toNat_lt
  unfold key
  omega

/-- The last layer's key: the tree `0` and the leaf `tree0 / 32`. -/
theorem key2_toNat :
    (r.key 2).tree.toNat = 0 ∧ (r.key 2).leaf.toNat = r.tree0.toNat / 32 := by
  have h := ofIndex_toNat 2 r.idx (s := 10) (h := 18) rfl rfl (by omega) (by omega)
  have := r.idx_toNat_eq
  have := r.leaf0_toNat_lt
  have := r.tree0_toNat_lt
  unfold key
  omega

end Run

end

end NativeRustcArm.SphincsVerifyProof
