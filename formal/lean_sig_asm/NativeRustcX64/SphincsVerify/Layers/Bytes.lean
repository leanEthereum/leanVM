module

public import NativeRustcX64.SphincsVerify.Layers.Calls

/-!
# Byte facts of the layers' calls

`keyOfMem_eq`: an `OtsKey` struct written as its layer's word, its tree's word and its leaf's
little-endian bytes is `keyOfMem` of the memory. `low4_leWord32`: the low bytes of a value are the
little-endian bytes of its `u32`. `ofNat_leNat_leWord32`: a counter read from its bytes.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym NativeRustcX64.SphincsVerifyProof.Parse
  LeanVM.Protocol.KeccakHash

public section

theorem leWord32_eq_u32Bytes (x : UInt32) : leWord32 x = u32Bytes x := by
  apply List.ext_getElem (by simp [leWord32, be32, u32Bytes, NativeRustc.leBytes])
  intro i h1 _
  have hi : i < 4 := by simpa [leWord32, be32] using h1
  apply UInt8.toNat_inj.mp
  interval_cases i <;>
    simp [leWord32, be32, u32Bytes, NativeRustc.leBytes, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']

theorem length_leWord32 (x : UInt32) : (leWord32 x).length = 4 := by
  rw [leWord32_eq_u32Bytes]; rfl

/-- A `u32` read from its little-endian bytes. -/
theorem ofNat_leNat_leWord32 (x : UInt32) : UInt32.ofNat (leNat (leWord32 x)) = x := by
  rw [leWord32_eq_u32Bytes, u32Bytes, leNat_bytes]
  apply UInt32.toNat_inj.mp
  have h : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  simp only [UInt32.toNat_ofNat']
  omega

/-- A `u64` read from its little-endian bytes. -/
theorem ofNat_leNat_wordBytes (w : UInt64) : UInt64.ofNat (leNat (wordBytes w)) = w := by
  rw [wordBytes_eq_leBytes, leNat_bytes]
  apply UInt64.toNat_inj.mp
  have h : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  simp only [UInt64.toNat_ofNat']
  omega

/-- A byte read from the first byte of a layer's word. -/
theorem leNat_take_one (l : Nat) (hl : l < 256) : leNat ((wordBytes l.toUInt64).take 1) = l := by
  rw [wordBytes_eq_leBytes]
  have : (leBytes l.toUInt64.toNat 8).take 1 = [UInt8.ofNat l.toUInt64.toNat] := by
    simp [leBytes, List.range_succ]
  rw [this]
  simp only [leNat, List.foldr_cons, List.foldr_nil, UInt8.toNat_ofNat', Nat.toUInt64_eq,
    UInt64.toNat_ofNat']
  omega

/-- An `OtsKey` as its struct in memory: the layer's word, the tree's, the leaf's bytes. -/
@[expose] def KeyAt (d : DataMem) (a : BitVec 64) (k : OtsKey) : Prop :=
  BytesAt d a (wordBytes k.layer.toUInt64) ∧ BytesAt d (a + 8) (wordBytes k.tree) ∧ BytesAt d (a + 16) (leWord32 k.leaf)

theorem keyOfMem_eq {d : DataMem} {a : BitVec 64} {k : OtsKey} (h : KeyAt d a k) (hl : k.layer < 256) :
    keyOfMem d a = k := by
  obtain ⟨h0, h1, h2⟩ := h
  have e0 : bytesOf d a 1 = (wordBytes k.layer.toUInt64).take 1 := by
    apply List.ext_getElem (by simp [bytesOf, NativeRustc.length_wordBytes])
    intro i h1 h2
    have hi : i = 0 := by simp [bytesOf] at h1; omega
    subst hi
    have := h0 0 (by simp [NativeRustc.length_wordBytes])
    simp only [bytesOf, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [this]
    rfl
  have e1 := h1.bytesOf
  rw [NativeRustc.length_wordBytes] at e1
  have e2 := h2.bytesOf
  rw [length_leWord32] at e2
  obtain ⟨layer, tree, leaf⟩ := k
  simp only [keyOfMem, e0, e1, e2, leNat_take_one layer hl, ofNat_leNat_wordBytes,
    ofNat_leNat_leWord32]

end

end NativeRustcX64.SphincsVerifyProof.Layers
