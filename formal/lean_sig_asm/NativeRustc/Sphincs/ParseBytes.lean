module

public import NativeRustc.Sphincs.Model

/-!
# The signature's fields as slices of its bytes

`Signature.fromBytes`' fields as slices of the bytes: an opening's path is one slice
(`flatten_slices`), so are a layer's chain values and its path's nodes.
-/

@[expose] public section

namespace NativeRustc.Sphincs

open LeanVM.Protocol.KeccakHash Native.Keccak

/-- A slice split in two. -/
theorem slice_add (S : List UInt8) (a m k : Nat) :
    slice S a (m + k) = slice S a m ++ slice S (a + m) k := by
  simp only [slice, List.take_add, List.drop_drop]

/-- Consecutive 16-byte slices make one slice. -/
theorem flatten_slices (S : List UInt8) (a : Nat) :
    ∀ n, ((List.range n).map fun z ↦ slice S (a + 16 * z) 16).flatten = slice S a (16 * n)
  | 0 => by simp [slice]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_slices S a n,
      show 16 * (n + 1) = 16 * n + 16 by omega, slice_add]
    simp

end NativeRustc.Sphincs
