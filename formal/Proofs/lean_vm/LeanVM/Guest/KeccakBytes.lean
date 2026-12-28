/-
  LeanVM.Guest.KeccakBytes

  The deployed Keccak-256 as the guest's hashes read it: LeanDA's 32 bytes and the schemes' 256
  bits.
-/

module

public import Spec.Keccak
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

end
