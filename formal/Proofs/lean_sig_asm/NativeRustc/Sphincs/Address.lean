module

public import NativeRustc.Sphincs.Model
public import NativeRustc.HashBytes
public import Spec.Schemes.LeanSphincs

/-!
# The address and the tweakable hash are the statement's

`bigEndian`, the statement's big-endian bytes, is `u32::to_be_bytes` and `u64::to_be_bytes` of the
number cut to the width (`bigEndian_four`, `bigEndian_eight`); the statement's address is the Rust
code's `adrs` (`address_eq`), and its tweakable hash is `th` (`th_eq`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

/-! ## Big-endian bytes -/

theorem bigEndian_one (x : Nat) : _root_.HashSig.bigEndian 1 x = [x.toUInt8] := by
  simp [_root_.HashSig.bigEndian]

/-- **`u32::to_be_bytes`** of a number cut to 32 bits. -/
theorem bigEndian_four (x : Nat) : _root_.HashSig.bigEndian 4 x = be32 x.toUInt32 := by
  simp only [_root_.HashSig.bigEndian, be32, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt32, UInt32.toNat_ofNat] <;>
    omega

/-- **`u64::to_be_bytes`** of a number cut to 64 bits. -/
theorem bigEndian_eight (x : Nat) : _root_.HashSig.bigEndian 8 x = be64 x.toUInt64 := by
  simp only [_root_.HashSig.bigEndian, be64, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt64, UInt64.toNat_ofNat] <;>
    omega

/-- **The statement's address** is `adrs` of the numbers cut to the words' widths. -/
theorem address_eq (layer tree type keyPair word2 word3 : Nat) :
    _root_.HashSig.address layer tree type keyPair word2 word3 =
      adrs layer tree.toUInt64 type.toUInt8 keyPair.toUInt32 word2.toUInt32 word3.toUInt32 := by
  simp only [_root_.HashSig.address, adrs, bigEndian_one, bigEndian_four, bigEndian_eight,
    List.nil_append, List.cons_append, List.append_assoc]

/-- **`th` is the statement's tweakable hash.** -/
theorem th_eq (P a x : List UInt8) : _root_.HashSig.th P a x = th P a x :=
  rfl

end NativeRustc.Sphincs
