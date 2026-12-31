module

public import Spec.Keccak

@[expose] public section

/-!
# A digest as 32 bytes

The proofs' random oracle answers Keccak-256 as `32` bytes (`Common.DigestBytes`).
-/

namespace Common

/-- A 32-byte Keccak-256 digest. -/
abbrev DigestBytes := Vector UInt8 32

end Common

end
