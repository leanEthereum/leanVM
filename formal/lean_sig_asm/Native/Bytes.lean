module

public import Native.Keccak.LittleEndian

/-!
# Bytes, words and the schemes' hash

Byte strings as words: a 256-bit value is four words, low first (`word256`), and `H` over
Keccak-f[1600] is `keccak256`'s four lanes (`keccakHash_keccakF`).
-/

@[expose] public section

namespace Native

open LeanVM.Protocol.KeccakHash HashSig HashSig.OverPermutation Keccak

/-- Word `i` of a 256-bit value, low first. -/
def word256 (v : BitVec 256) (i : Nat) : UInt64 := UInt64.ofNat (v.toNat / 2 ^ (64 * i))

theorem littleEndianBytes_32 (v : BitVec 256) :
    littleEndianBytes 32 v = wordsBytes ((List.range 4).map (word256 v)) := by
  refine Proof.littleEndianBytes_eq_wordsBytes 32 v _ (by simp) fun q hq ↦ ?_
  simp only [List.length_map, List.length_range] at hq
  simp [List.getD_eq_getElem?_getD, hq, word256, UInt64.toNat_ofNat']

/-- `H` over Keccak-f[1600] is the little-endian number of `keccak256`'s four lanes. -/
theorem keccakHash_keccakF (input : HashInput) :
    Id.run (keccakHash (m := Id) LeanVM.Semantics.keccakF1600 input) =
      BitVec.ofNat 256 (∑ i : Fin 4, (keccak256 input)[i].toNat * 2 ^ (64 * i.val)) := by
  rw [← Proof.foldr_digestBytes, keccakHash, Id.run_map]
  rfl

end Native
