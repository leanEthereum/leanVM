module

public import NativeRustc.Sphincs.Model

/-!
# The signature's fields as slices of its bytes

`Signature.fromBytes`' fields as slices of the bytes: an opening's path is one slice
(`flatten_slices`), so are a layer's chain values and its path's nodes. A counter's bytes read back
big-endian (`be32_be32Of`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open LeanVM.Protocol.KeccakHash Native.Keccak

/-- A slice split in two. -/
theorem slice_add (S : List UInt8) (a m k : Nat) :
    slice S a (m + k) = slice S a m ++ slice S (a + m) k := by
  simp only [slice, List.take_add, List.drop_drop]

/-- Consecutive 18-byte slices make one slice. -/
theorem flatten_slices (S : List UInt8) (a : Nat) :
    ∀ n, ((List.range n).map fun z ↦ slice S (a + 18 * z) 18).flatten = slice S a (18 * n)
  | 0 => by simp [slice]
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.flatten_append, flatten_slices S a n,
      show 18 * (n + 1) = 18 * n + 18 by omega, slice_add]
    simp

/-- `u32::from_be_bytes` of four bytes, written back with `to_be_bytes`. -/
theorem be32_be32Of (b : List UInt8) (hb : b.length = 4) : be32 (be32Of b) = b := by
  match b, hb with
  | [b0, b1, b2, b3], _ =>
    simp only [be32Of, beNat, leNat, List.take_of_length_le (by simp : [b0, b1, b2, b3].length ≤ 4),
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.foldr_cons,
      List.foldr_nil, be32]
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp [UInt32.toNat_shiftRight, UInt32.toNat_ofNat, Nat.shiftRight_eq_div_pow] <;> omega

/-- A counter's bytes in memory (`u32::to_le_bytes`) are its raw bytes reversed. -/
theorem le32_be32Of (b : List UInt8) (hb : b.length = 4) : (be32 (be32Of b)).reverse = b.reverse := by
  rw [be32_be32Of b hb]

end NativeRustc.Sphincs
