module

public import NativeRustcX64.SphincsVerify.Layers.Blocks

/-!
# The numbers of the layers' keys

The 32-bit operations the blocks apply to the index's words give the keys' fields (`tree1_val`,
`leaf1_low`, `tree2_zero`, `leaf2_low`), for an index below `2 ^ 30`; the low four bytes of a word
as its `u32`'s (`take4_wordBytes`) and a word loaded from its bytes (`load_word_eq`).
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

theorem toNat_shr5 (a : UInt64) : (a >>> (5 : UInt64)).toNat = a.toNat / 2 ^ 5 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem toNat_shr10 (a : UInt64) : (a >>> (10 : UInt64)).toNat = a.toNat / 2 ^ 10 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem toNat_shr20 (a : UInt64) : (a >>> (20 : UInt64)).toNat = a.toNat / 2 ^ 20 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem toNat_and31 (a : UInt64) : (a &&& 31).toNat = a.toNat % 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 5

theorem toNat_and1048575 (a : UInt64) : (a &&& 1048575).toNat = a.toNat % 1048576 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 20

/-- A word loaded from its bytes. -/
theorem load_word_eq [Kraken.Labels] (env : Env) {r o : Nat} {w : UInt64}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (wordBytes w)) :
    env.load r o 8 = w.toBitVec := by
  rw [Sym.Env.load_of_bytesAt (length_wordBytes w) h]
  exact ofInt_ofBytes_wordBytes w

/-- Layer 0's leaf: the low four bytes of the word `idx & 31` are the `u32`'s. -/
theorem take4_wordBytes (w : UInt64) : (wordBytes w).take 4 = le32 w.toUInt32 := by
  have hL := low4_of_toNat w.toBitVec w.toUInt32 (by simp [UInt64.toNat_toUInt32])
  rw [show wordBytes w = regBytes w.toBitVec by rw [regBytes_eq_wordBytes]]
  apply List.ext_getElem (by simp [hL.1, length_regBytes])
  intro i h1 h2
  have hi : i < 4 := by simpa [length_regBytes] using h1
  simp only [List.getElem_take, regBytes, List.getElem_map, List.getElem_range]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] using hL.2 i hi

/-- Layer 1's tree word: the 32-bit shift of the low half of the index. -/
theorem tree1_val (idx : UInt64) (h : idx.toNat < 2 ^ 30) (x : BitVec 64) (hx : x = idx.toBitVec) :
    BinOp.apply .shr .W32 x (BitVec.ofNat 64 10) =
      ((idx >>> (5 : UInt64)) >>> (5 : UInt64)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [shr10_toNat, hx]
  have e2 : ((idx >>> (5 : UInt64)) >>> (5 : UInt64)).toBitVec.toNat = idx.toNat / 2 ^ 5 / 2 ^ 5 := by
    rw [UInt64.toNat_toBitVec, toNat_shr5, toNat_shr5]
  rw [e2, UInt64.toNat_toBitVec]
  omega

/-- Layer 1's leaf: the low bytes of the masked low half of `idx >> 5`. -/
theorem leaf1_low (idx : UInt64) (x : BitVec 64) (hx : x = (idx >>> (5 : UInt64)).toBitVec) :
    Low4 (BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 31))
      (le32 (((idx >>> (5 : UInt64)) &&& 31).toUInt32)) := by
  refine low4_of_toNat _ _ ?_
  rw [and31_toNat, trunc32_toNat, hx, UInt64.toNat_toUInt32, toNat_and31, toNat_shr5]
  simp only [UInt64.toNat_toBitVec, toNat_shr5]
  omega

theorem tree2_zero (idx : UInt64) (h : idx.toNat < 2 ^ 30) :
    (idx >>> (10 : UInt64)) >>> (20 : UInt64) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_shr20, toNat_shr10]
  simp only [UInt64.toNat_zero]
  omega

/-- Layer 2's leaf: the 32-bit shift of the word `idx >> 5`. -/
theorem leaf2_low (idx : UInt64) (h : idx.toNat < 2 ^ 30) (x : BitVec 64)
    (hx : x = (idx >>> (5 : UInt64)).toBitVec) :
    Low4 (BinOp.apply .shr .W32 x (BitVec.ofNat 64 5))
      (le32 (((idx >>> (10 : UInt64)) &&& 1048575).toUInt32)) := by
  refine low4_of_toNat _ _ ?_
  rw [shr5_toNat, hx, UInt64.toNat_toUInt32, toNat_and1048575, toNat_shr10]
  simp only [UInt64.toNat_toBitVec, toNat_shr5]
  omega

/-- **A key's bytes** from its three fields. -/
theorem bytesAt_keyBytes (r : Run) {d : DataMem} {k : OtsKey}
    (h0 : BytesAt d (r.off 768) (wordBytes k.layer.toUInt64))
    (h1 : BytesAt d (r.off 776) (wordBytes k.tree)) (h2 : BytesAt d (r.off 784) (le32 k.leaf)) :
    BytesAt d (r.off 768) (keyBytes k) :=
  BytesAt.append h0 (by
    rw [length_wordBytes, Run.off_add]
    exact BytesAt.append h1 (by rw [length_wordBytes, Run.off_add]; exact h2))

end

end NativeRustcX64.SphincsVerifyProof.Layers
