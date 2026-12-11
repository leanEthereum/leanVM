module

public import NativeRustcX64.SphincsVerify.Layers.Key
public import NativeRustcX64.SphincsVerify.SigImage
public import NativeRustcX64.Spec.Sphincs

/-!
# Byte facts of the layers' calls

`keyBytes`: an `OtsKey` as its struct in memory (the layer's word, the tree's, the leaf's
little-endian bytes), and `keyOfMem_eq`: `keyOfMem` of those bytes. `ofNat_toNat_load4`: a counter
read from its bytes. `digestsOfMem_eq`: the digests a callee reads are the slices of the signature's
bytes.
-/

namespace NativeRustcX64.SphincsVerifyProof.Layers

open NativeRustc NativeRustc.Sphincs NativeRustcX64.Sym LeanVM.Protocol.KeccakHash

public section

theorem length_le32 (x : UInt32) : (le32 x).length = 4 := by simp [le32, be32]

theorem le32_eq_u32Bytes (x : UInt32) : le32 x = u32Bytes x := by
  apply List.ext_getElem (by simp [le32, be32, u32Bytes, NativeRustc.leBytes])
  intro i h1 _
  have hi : i < 4 := by simpa [le32, be32] using h1
  apply UInt8.toNat_inj.mp
  interval_cases i <;>
    simp [le32, be32, u32Bytes, NativeRustc.leBytes, UInt32.toNat_toUInt8,
      UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']

/-- A `u32` read from its little-endian bytes. -/
theorem ofNat_leNat_le32 (x : UInt32) : UInt32.ofNat (leNat (le32 x)) = x := by
  rw [le32_eq_u32Bytes, u32Bytes, leNat_bytes]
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

/-- A counter loaded from its bytes. -/
theorem ofNat_toNat_load4 (c : UInt32) :
    UInt32.ofNat (BitVec.ofInt 64 (Int.ofBytes (le32 c))).toNat = c := by
  rw [ofBytes_eq_leNat]
  have h := ofNat_leNat_le32 c
  apply UInt32.toNat_inj.mp
  have h' := congrArg UInt32.toNat h
  simp only [UInt32.toNat_ofNat', BitVec.toNat_ofNat] at h' ⊢
  omega

theorem le32_be32Of (b : List UInt8) (hb : b.length = 4) : le32 (be32Of b) = b.reverse := by
  rw [le32, be32_be32Of b hb]

/-- **An `OtsKey` as its struct in memory**: the layer's word, the tree's, the leaf's bytes. -/
@[expose] def keyBytes (k : OtsKey) : List UInt8 :=
  wordBytes k.layer.toUInt64 ++ (wordBytes k.tree ++ le32 k.leaf)

theorem length_keyBytes (k : OtsKey) : (keyBytes k).length = 20 := by
  simp [keyBytes, length_wordBytes, length_le32]

/-- **The struct read back**: `keyOfMem` of the bytes of a key is the key. -/
theorem keyOfMem_eq {d : DataMem} {a : BitVec 64} {k : OtsKey} (h : BytesAt d a (keyBytes k))
    (hl : k.layer < 256) : keyOfMem d a = k := by
  obtain ⟨h0, h⟩ := bytesAt_split h
  rw [length_wordBytes] at h
  obtain ⟨h1, h2⟩ := bytesAt_split h
  rw [length_wordBytes, Sym.addr_add] at h2
  have e0 : bytesOf d a 1 = (wordBytes k.layer.toUInt64).take 1 := by
    apply List.ext_getElem (by simp [bytesOf, length_wordBytes])
    intro i h1 h2
    have hi : i = 0 := by simp [bytesOf] at h1; omega
    subst hi
    have := h0 0 (by simp [length_wordBytes])
    simp only [bytesOf, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [this]
    rfl
  have e1 : bytesOf d (a + 8) 8 = wordBytes k.tree := by
    have := h1.bytesOf
    rw [length_wordBytes] at this
    exact this
  have e2 : bytesOf d (a + 16) 4 = le32 k.leaf := by
    have := h2.bytesOf
    rw [length_le32] at this
    exact this
  obtain ⟨layer, tree, leaf⟩ := k
  simp only [keyOfMem, e0, e1, e2, leNat_take_one layer hl, ofNat_leNat_wordBytes,
    ofNat_leNat_le32]

/-- The first `n` bytes of a byte string in memory. -/
theorem bytesOf_take {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) (n : Nat)
    (hn : n ≤ bs.length) : bytesOf d a n = bs.take n := by
  have := h.bytesOf
  rw [← this]
  apply List.ext_getElem (by simp [bytesOf]; omega)
  intro i h1 h2
  simp [bytesOf]

/-- **The digests a callee reads** are the signature's slices. -/
theorem digestsOfMem_eq {d : DataMem} {p : BitVec 64} {S : List UInt8} {b n : Nat}
    (hS : b + 18 * n ≤ S.length) (h : BytesAt d p (slice S b (18 * n))) :
    digestsOfMem d p n = (List.range n).map fun i ↦ slice S (b + 18 * i) 18 := by
  unfold digestsOfMem
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' : i < n := List.mem_range.mp hi
  have hl : (slice S b (18 * n)).length = 18 * n := length_slice hS
  have h1 := bytesAt_slice h (18 * i) 18 (by omega)
  have e : ((slice S b (18 * n)).drop (18 * i)).take 18 = slice S (b + 18 * i) 18 := by
    simp only [slice, List.drop_take, List.take_take, List.drop_drop]
    congr 1
    omega
  rw [e] at h1
  have h2 := h1.bytesOf
  rwa [length_slice (by omega)] at h2

end

end NativeRustcX64.SphincsVerifyProof.Layers
