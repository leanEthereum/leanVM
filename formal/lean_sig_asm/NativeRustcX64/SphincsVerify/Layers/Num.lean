module

public import NativeRustcX64.SphincsVerify.Layers.Blocks

/-!
# The numbers of the layers' keys

The 32-bit operations the blocks apply to the index's words give the keys' fields (`tree1_val`,
`leaf1_low`, `tree2_zero`, `leaf2_low`), for an index below `2 ^ 28`; a word loaded from its bytes
(`load_word_eq`) and the low bytes of a truncated word (`low4_trunc_load`).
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

theorem toNat_shr18 (a : UInt64) : (a >>> (18 : UInt64)).toNat = a.toNat / 2 ^ 18 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem toNat_and31 (a : UInt64) : (a &&& 31).toNat = a.toNat % 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 5

theorem toNat_and262143 (a : UInt64) : (a &&& 262143).toNat = a.toNat % 262144 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 18

/-- A word loaded from its bytes. -/
theorem load_word_eq [Labels] (env : Env) {r o : Nat} {w : UInt64}
    (h : BytesAt env.mem0 (env.base r + BitVec.ofNat 64 o) (wordBytes w)) :
    env.load r o 8 = w.toBitVec := by
  rw [Sym.Env.load_of_bytesAt (length_wordBytes w) h]
  exact ofInt_ofBytes_wordBytes w

/-- The low bytes of a truncated loaded word. -/
theorem low4_trunc_load [Labels] (env : Env) {r o : Nat} {w : UInt64}
    (h : env.load r o 8 = w.toBitVec) :
    Low4 ((Sym.un .trunc .W32 (.load r o 8)).eval env) (le32 w.toUInt32) := by
  refine low4_of_toNat _ _ ?_
  show w.toUInt32.toNat = (UnOp.apply .trunc .W32 (env.load r o 8)).toNat % 2 ^ 32
  rw [h, trunc32_toNat, UInt64.toNat_toUInt32]
  simp [UInt64.toNat_toBitVec]

/-- Layer 1's tree word: the 32-bit shift of the low half of the loaded word. -/
theorem tree1_val (idx : UInt64) (h : idx.toNat < 2 ^ 28) (x : BitVec 64)
    (hx : x = (idx >>> (5 : UInt64)).toBitVec) :
    BinOp.apply .shr .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 5) =
      ((idx >>> (5 : UInt64)) >>> (5 : UInt64)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [shr5_toNat, trunc32_toNat, hx]
  have e1 : (idx >>> (5 : UInt64)).toBitVec.toNat = idx.toNat / 2 ^ 5 := toNat_shr5 idx
  have e2 : ((idx >>> (5 : UInt64)) >>> (5 : UInt64)).toBitVec.toNat = idx.toNat / 2 ^ 5 / 2 ^ 5 := by
    rw [UInt64.toNat_toBitVec, toNat_shr5, toNat_shr5]
  rw [e1, e2]
  omega

/-- Layer 1's leaf: the low bytes of the masked half word. -/
theorem leaf1_low (idx : UInt64) (h : idx.toNat < 2 ^ 28) (x : BitVec 64)
    (hx : x = (idx >>> (5 : UInt64)).toBitVec) :
    Low4 (BinOp.apply .and .W32 x (BitVec.ofNat 64 31))
      (le32 (((idx >>> (5 : UInt64)) &&& 31).toUInt32)) := by
  refine low4_of_toNat _ _ ?_
  rw [and31_toNat, hx, UInt64.toNat_toUInt32, toNat_and31, toNat_shr5]
  simp only [UInt64.toNat_toBitVec, toNat_shr5]
  omega

theorem tree2_zero (idx : UInt64) (h : idx.toNat < 2 ^ 28) :
    (idx >>> (10 : UInt64)) >>> (18 : UInt64) = 0 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_shr18, toNat_shr10]
  simp only [UInt64.toNat_zero]
  omega

/-- Layer 2's leaf: the 32-bit shift of the loaded word `(idx >> 5) << 5`. -/
theorem leaf2_low (idx : UInt64) (h : idx.toNat < 2 ^ 28) (x : BitVec 64)
    (hx : x = ((idx >>> (5 : UInt64)) <<< (5 : UInt64)).toBitVec) :
    Low4 (BinOp.apply .shr .W32 x (BitVec.ofNat 64 10))
      (le32 (((idx >>> (10 : UInt64)) &&& 262143).toUInt32)) := by
  refine low4_of_toNat _ _ ?_
  rw [shr10_toNat, hx, UInt64.toNat_toUInt32, toNat_and262143, toNat_shr10]
  simp only [UInt64.toNat_toBitVec, UInt64.toNat_shiftLeft, toNat_shr5,
    show (5 : UInt64).toNat = 5 from rfl, Nat.shiftLeft_eq, Nat.reduceMod, Nat.reducePow]
  omega

/-- **A key's bytes** from its three fields. -/
theorem bytesAt_keyBytes (r : Run) {d : DataMem} {k : OtsKey}
    (h0 : BytesAt d (r.off 120) (wordBytes k.layer.toUInt64))
    (h1 : BytesAt d (r.off 128) (wordBytes k.tree)) (h2 : BytesAt d (r.off 136) (le32 k.leaf)) :
    BytesAt d (r.off 120) (keyBytes k) :=
  BytesAt.append h0 (by
    rw [length_wordBytes, Run.off_add]
    exact BytesAt.append h1 (by rw [length_wordBytes, Run.off_add]; exact h2))

end

end NativeRustcX64.SphincsVerifyProof.Layers
