/-
  LeanVM.Guest.Pcs.ShakeChain

  SHAKE256-320 over Keccak-f[1600] as `absorbChunks` of its padded message, and a chain of `KECCAK`
  atoms over cells that hold the padded message.
-/

module

public import LeanVM.Protocol.Pcs.Shake
public import LeanVM.Guest.Value.KeccakSponge

/-!
# SHAKE256-320 as a chain of `KECCAK`s

A chain of `KECCAK` atoms over message cells is `absorbChunks` of the cells' bytes, with no padding
(`chain_absorb`, `Value/KeccakSponge.lean`). SHAKE256's padding is not the compiler's: a program
writes it as data, in cells that hold `shakePadBytes` of the message.

* `shake256_320`: SHAKE256-320 over Keccak-f[1600];
* `shake256_320_eq_absorbChunks`, `shake256_320_append`: it is `absorbChunks` of the padded message
  from the zero state, or from the state after a prefix of whole blocks;
* `shake256_320_pair`: a node's hash is Keccak-f[1600] of `pairBlock`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Guest.Value.Keccak

/-- **SHAKE256-320** over Keccak-f[1600]. -/
def shake256_320 (data : Bytes) : Digest320 := shake256_320With (M := Id) keccakF1600 data

/-- `absorbChunksWith` over Keccak-f[1600] in `Id` is `absorbChunks`. -/
theorem absorbChunksWith_keccakF : ∀ (n : ℕ) (state : KeccakState) (bytes : Bytes),
    absorbChunksWith (m := Id) keccakF1600 n state bytes =
      absorbChunks n state bytes
  | 0, _, _ => rfl
  | n + 1, _, _ => absorbChunksWith_keccakF n _ _

/-- **SHAKE256-320 is `absorbChunks` of the padded message from the zero state**, read to its first
five lanes. -/
theorem shake256_320_eq_absorbChunks (data : Bytes) :
    shake256_320 data =
      digest320Of (absorbChunks (data.length / rate + 1) zeroState (shakePadBytes data)) := by
  rw [shake256_320, shake256_320With_eq_absorbChunksWith, absorbChunksWith_keccakF]
  rfl

/-- **SHAKE256-320 after a prefix of whole blocks**: the prefix's blocks, then the padded rest. -/
theorem shake256_320_append (pre data : Bytes) (n : ℕ) (h : pre.length = rate * n) :
    shake256_320 (pre ++ data) =
      digest320Of (absorbChunks (data.length / rate + 1) (absorbChunks n zeroState pre)
        (shakePadBytes data)) := by
  have hl : (pre ++ data).length / rate = n + data.length / rate := by
    rw [List.length_append, h, Nat.mul_comm, Nat.add_comm,
      Nat.add_mul_div_right _ _ (by simp [rate]), Nat.add_comm]
  rw [shake256_320_eq_absorbChunks, hl, shakePadBytes, padBytesWith_append _ pre data n h,
    Nat.add_assoc, absorbChunks_append _ _ _ _ _ h]

/-- **A node's hash is Keccak-f[1600] of `pairBlock`**, read to its first five lanes. -/
theorem shake256_320_pair (left right : Digest320) :
    shake256_320 (digestBytes left ++ digestBytes right) =
      digest320Of (keccakF1600 (pairBlock left right)) :=
  hashPairWith_eq (M := Id) keccakF1600 left right

end LeanPcs

end
