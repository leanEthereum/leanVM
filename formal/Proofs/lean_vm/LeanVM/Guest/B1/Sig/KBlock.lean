/-
  LeanVM.Guest.B1.Sig.KBlock

  Keccak-256 of a message shorter than a block as one permutation, and the schemes' truncated hash as its
  first bytes.
-/

module

public import Common.LeanXmss.Fields
public import LeanVM.Core.Value.KeccakSponge
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Guest.B1.Sig.Bytes

/-!
# One block

Keccak-256 of a message shorter than a block is the first four lanes of one permutation of its padded
block (`keccak256_one`). The schemes' hash, truncated to `20` bytes, is the digest's first `20`
(`le20_keccakHash`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## Keccak-256 of one block -/

/-- **Keccak-256 of a message shorter than a block**: one permutation of its padded block. -/
theorem keccak256_one (data : List UInt8) (h : data.length < 136) :
    keccak256 data = digestOf (keccakF1600 (xorRate zeroState (padBlock data))) := by
  rw [keccak256_eq_absorbChunks, ← absorbBlock_eq]
  have h0 : data.length / rate = 0 := Nat.div_eq_of_lt h
  simp only [h0, padBytes, Nat.mul_zero, List.take_zero, List.drop_zero, List.nil_append,
    absorbChunks, absorbBlock_take]

/-! ## The schemes' truncated hash -/

/-- A digest's 32 bytes. -/
theorem length_digestBytes (d : Digest256) : (digestBytes d).length = 32 := by
  rw [digestBytes_eq]
  simp

/-- **The schemes' hash, truncated to 20 bytes, is the digest's first 20 bytes.** -/
theorem le20_keccakHash (data : List UInt8) :
    HashSig.littleEndianBytes 20 (HashSig.truncateHash
        (Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 data))) =
      (digestBytes (keccak256 data)).take 20 := by
  have h := leBytes_leNat (digestBytes (keccak256 data))
  rw [length_digestBytes] at h
  have e : Id.run (HashSig.OverPermutation.keccakHash (m := Id) keccakF1600 data) =
      BitVec.ofNat 256 (leNat (digestBytes (keccak256 data))) := rfl
  have ht : ∀ N : ℕ, (HashSig.truncateHash (BitVec.ofNat 256 N)).toNat = N % 256 ^ 20 := fun N ↦ by
    simp only [HashSig.truncateHash, HashSig.digestBits, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  rw [e]
  refine (bytesLE_eq 20 _).trans ((congrArg (leBytes · 20) (ht _)).trans ?_)
  rw [leBytes_mod, ← leBytes_take (show 20 ≤ 32 by decide), h]

end
end LeanVM.Guest.B1.Sig
