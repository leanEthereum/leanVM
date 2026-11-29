module

public import X86.Sym.ByteChain

/-!
# Bytes of known words

A mapped word whose value is known gives its bytes (`byteOf_word`), little-endian.
-/

namespace X86

@[expose] public section

/-- The bytes of a word whose value is known: its little-endian bytes. -/
theorem byteOf_word {d : DataMem} {a v : BitVec 64} (hm : Mapped d a 8) (h : word d a = v) {i : Nat} (hi : i < 8) :
    (d.get? (a + BitVec.ofNat 64 i)).getD 0 = UInt8.ofNat (v.toNat / 256 ^ i) := by
  rw [word_eq hm] at h
  have hv := congrArg BitVec.toNat h
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at hv
  simp only [List.map_cons, List.map_nil, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat] at hv
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  have b1 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 1)).getD 0)
  have b2 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 2)).getD 0)
  have b3 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 3)).getD 0)
  have b4 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 4)).getD 0)
  have b5 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 5)).getD 0)
  have b6 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 6)).getD 0)
  have b7 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 7)).getD 0)
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.reducePow] at b0 b1 b2 b3 b4 b5 b6 b7 ⊢
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Nat.pow_zero, Nat.pow_succ, Nat.one_mul] <;> omega

end

end X86
