module

public import NativeRustc.Bytes
public import Mathlib.Tactic.Linarith

/-!
# Little-endian numbers

The bytes of a little-endian number (`leNat_append`, `leNat_lt`, `leNat_div_mod`).
-/

@[expose] public section

namespace NativeRustc

open HashSig LeanVM.Protocol.KeccakHash Native Native.Keccak

/-! ## Little-endian numbers -/

theorem leNat_cons (x : UInt8) (b : List UInt8) : leNat (x :: b) = x.toNat + 256 * leNat b := rfl

/-- The number of an append. -/
theorem leNat_append (a b : List UInt8) : leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b := by
  induction a with
  | nil => simp [leNat]
  | cons x a ih =>
    rw [List.cons_append, leNat_cons, leNat_cons, ih, List.length_cons, pow_succ]
    ring

/-- A number of `n` bytes is below `256^n`. -/
theorem leNat_lt (b : List UInt8) : leNat b < 256 ^ b.length := by
  induction b with
  | nil => simp [leNat]
  | cons x b ih =>
    rw [leNat_cons, List.length_cons, pow_succ]
    have : x.toNat < 256 := x.toNat_lt
    nlinarith

/-- **Byte `k` of a little-endian number** is the `k`-th byte. -/
theorem leNat_div_mod (b : List UInt8) {k : Nat} (hk : k < b.length) :
    leNat b / 256 ^ k % 256 = b[k].toNat := by
  induction b generalizing k with
  | nil => simp at hk
  | cons x b ih =>
    have hx : x.toNat < 256 := x.toNat_lt
    cases k with
    | zero => simp [leNat_cons]
    | succ k =>
      rw [leNat_cons, pow_succ', ← Nat.div_div_eq_div_mul,
        show (x.toNat + 256 * leNat b) / 256 = leNat b by omega, List.getElem_cons_succ]
      exact ih (by simpa using hk)

end NativeRustc
