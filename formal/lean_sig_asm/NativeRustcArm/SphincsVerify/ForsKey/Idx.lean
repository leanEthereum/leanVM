module

public import NativeRustcArm.SphincsVerify.Basic
public import NativeRustc.Sphincs.Digest

/-!
# The first layer's key from the index words

The index is `tree0 << 5 | leaf0`, `tree0` below `2 ^ 23` and `leaf0` below `2 ^ 5`: the key of
layer `0` (the FORS address's) is `r.tree0` and `r.leaf0` (`Run.key0_tree`, `Run.key0_leaf`).
-/

namespace NativeRustcArm.SphincsVerifyProof

open NativeRustc NativeRustc.Sphincs

public section

namespace Run

variable (r : Run)

theorem tree0_lt : r.tree0.toNat < 2 ^ 23 := by
  rw [tree0, digestInt, toNat_and_mask _ (by omega)]
  exact Nat.mod_lt _ (by positivity)

theorem leaf0_lt : r.leaf0.toNat < 2 ^ 5 := by
  rw [leaf0, digestInt, toNat_and_mask _ (by omega)]
  exact Nat.mod_lt _ (by positivity)

/-- The index's number. -/
theorem idx_toNat : r.idx.toNat = r.tree0.toNat * 2 ^ 5 + r.leaf0.toNat := by
  have h1 := r.tree0_lt
  have h2 := r.leaf0_lt
  rw [r.idx_eq, UInt64.toNat_or, treeHi, UInt64.toNat_shiftLeft]
  simp only [UInt64.reduceToNat, Nat.reduceMod]
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), ← Nat.shiftLeft_add_eq_or_of_lt h2,
    Nat.shiftLeft_eq]

theorem key0_tree : (r.key 0).tree = r.tree0 := by
  have h1 := r.tree0_lt
  have h2 := r.leaf0_lt
  have e := r.idx_toNat
  have hh : layerHeights.getD 0 0 = 5 := rfl
  have hs : (layerHeights.take 0).sum = 0 := rfl
  show (r.idx >>> ((layerHeights.take 0).sum).toUInt64) >>> (layerHeights.getD 0 0).toUInt64 = _
  rw [hh, hs]
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMod, Nat.div_one]
  omega

theorem key0_leaf : (r.key 0).leaf = r.leaf0.toUInt32 := by
  have h1 := r.tree0_lt
  have h2 := r.leaf0_lt
  have e := r.idx_toNat
  have hh : layerHeights.getD 0 0 = 5 := rfl
  have hs : (layerHeights.take 0).sum = 0 := rfl
  show ((r.idx >>> ((layerHeights.take 0).sum).toUInt64) &&&
    ((1 <<< (layerHeights.getD 0 0).toUInt64) - 1)).toUInt32 = _
  rw [hh, hs]
  congr 1
  apply UInt64.toNat_inj.mp
  rw [toNat_and_mask _ (by omega : 5 < 64)]
  simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow,
    Nat.reducePow, Nat.reduceMod, Nat.div_one]
  omega

end Run

end

end NativeRustcArm.SphincsVerifyProof
