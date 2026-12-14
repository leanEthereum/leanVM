module

public import NativeRustc.Bytes
public import Mathlib.Tactic.Linarith

/-!
# Little-endian numbers

A little-endian number of `n` bytes is below `256^n` (`leNat_lt`).
-/

@[expose] public section

namespace NativeRustc

open LeanVM.Protocol.KeccakHash Native Native.Keccak

theorem leNat_cons (x : UInt8) (b : List UInt8) : leNat (x :: b) = x.toNat + 256 * leNat b := rfl

/-- A number of `n` bytes is below `256^n`. -/
theorem leNat_lt (b : List UInt8) : leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [leNat]
  | cons x b ih =>
    rw [leNat_cons, List.length_cons, pow_succ]
    have : x.toNat < 256 := x.toNat_lt
    nlinarith

end NativeRustc
