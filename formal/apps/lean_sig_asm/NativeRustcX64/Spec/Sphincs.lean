module

public import NativeRustcX64.Spec.Keccak
public import NativeRustc.Sphincs.Model

/-!
# Memory views for the leanSPHINCS functions

The bytes of an `OtsKey` struct and of a run of digests, as the Rust model sees them: the key holds
its layer in the byte at offset 0, its tree in the 8 bytes at 8 and its leaf in the 4 bytes at 16,
little endian; digests are 18 bytes each.
-/

namespace NativeRustcX64

open NativeRustc

@[expose] public section

/-- The `OtsKey` struct at `p`. -/
def keyOfMem (d : DataMem) (p : BitVec 64) : Sphincs.OtsKey :=
  ⟨leNat (bytesOf d p 1), UInt64.ofNat (leNat (bytesOf d (p + 8) 8)),
    UInt32.ofNat (leNat (bytesOf d (p + 16) 4))⟩

/-- The `n` digests of 18 bytes from `p`. -/
def digestsOfMem (d : DataMem) (p : BitVec 64) (n : Nat) : List (List UInt8) :=
  (List.range n).map fun i ↦ bytesOf d (p + BitVec.ofNat 64 (18 * i)) 18

end

end NativeRustcX64
