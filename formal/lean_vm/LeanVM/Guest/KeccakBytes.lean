/-
  LeanVM.Guest.KeccakBytes

  The deployed Keccak-256 as the guest's hashes read it: LeanDA's 32 bytes and the schemes' 256
  bits.
-/

module

public import Statement.Keccak
public import Common.DigestBytes

/-!
# Keccak-256's digest as bytes and as bits

`keccak256Bytes` is the digest as LeanDA reads it, 32 bytes; `keccakBits` as the schemes read it,
those bytes as one little-endian 256-bit number.
-/

@[expose] public section

namespace LeanVM.Da

open LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- Keccak-256 as LeanDA's hash: the digest's 32 bytes (`Digest256.toBytes`). -/
def keccak256Bytes (input : List UInt8) : Common.DigestBytes := (keccak256 input).toBytes

end LeanVM.Da

namespace LeanVM.Node

open LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- A digest as the schemes' 256-bit hash output: its 32 bytes as a little-endian number. -/
def digestBits (d : Digest256) : BitVec 256 :=
  BitVec.ofNat 256 ((digestBytes d).foldr (fun b acc ↦ b.toNat + 256 * acc) 0)

/-- Keccak-256 as the schemes' hash. -/
def keccakBits (input : List UInt8) : BitVec 256 := digestBits (keccak256 input)

end LeanVM.Node

end
