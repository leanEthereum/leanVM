module

public import NativeRustc.Bytes
public import Mathlib.Tactic.Linarith

/-!
# Little-endian numbers

A little-endian number of `n` bytes is below `256^n` (`leNat_lt`); the number of an append (`leNat_append`) and of
the first `m` bytes and the rest (`leNat_take`, `leNat_drop`).
-/

@[expose] public section

namespace NativeRustc

open LeanVM.Protocol.KeccakHash Native Native.Keccak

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

/-- The number of the first `m` bytes: the number modulo `256^m`. -/
theorem leNat_take (b : List UInt8) (m : Nat) : leNat (b.take m) = leNat b % 256 ^ m := by
  by_cases hm : m ≤ b.length
  · have hl : (b.take m).length = m := by simp [hm]
    conv_rhs => rw [← List.take_append_drop m b, leNat_append, hl]
    have := leNat_lt (b.take m)
    rw [hl] at this
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  · rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt
      (lt_of_lt_of_le (leNat_lt b) (Nat.pow_le_pow_right (by native_decide) (by omega)))]

/-- The number of the bytes after the first `k`: the number divided by `256^k`. -/
theorem leNat_drop (b : List UInt8) {k : Nat} (hk : k ≤ b.length) :
    leNat (b.drop k) = leNat b / 256 ^ k := by
  have hl : (b.take k).length = k := by simp [hk]
  conv_rhs => rw [← List.take_append_drop k b, leNat_append, hl]
  have := leNat_lt (b.take k)
  rw [hl] at this
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]

end NativeRustc
