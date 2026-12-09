module

public import NativeRustcArm.SphincsVerify.Core

namespace NativeRustcArm.SphincsVerifyProof
open NativeRustcArm.Sym NativeRustcArm.Sphincs.SphincsVerify

public section

/-- **`UBFX` on 64 bits** as a field of the value's number. -/
theorem ubfm64 (x : BitVec 64) (a b : Nat) (h : a ≤ b) (hb : b < 64) :
    (evalUBFM (w := .W64) x a b).toNat = x.toNat / 2 ^ a % 2 ^ (b - a + 1) := by
  unfold evalUBFM
  have hw : RegWidth.W64.bits = 64 := rfl
  simp only [hw, Nat.mod_eq_of_lt (show a < 64 by omega), Nat.mod_eq_of_lt hb, ge_iff_le, h,
    ↓reduceIte]
  simp [BitVec.take, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a < 64 by omega), Nat.mod_eq_of_lt hb, show (18446744073709551616 : Nat) = 2 ^ 64 from rfl]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **`UBFX` on 32 bits** as a field of the value's number. -/
theorem ubfm32 (x : BitVec 32) (a b : Nat) (h : a ≤ b) (hb : b < 32) :
    (evalUBFM (w := .W32) x a b).toNat = x.toNat / 2 ^ a % 2 ^ (b - a + 1) := by
  unfold evalUBFM
  have hw : RegWidth.W32.bits = 32 := rfl
  simp only [hw, Nat.mod_eq_of_lt (show a < 32 by omega), Nat.mod_eq_of_lt hb, ge_iff_le, h,
    ↓reduceIte]
  simp [BitVec.take, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (show a < 32 by omega), Nat.mod_eq_of_lt hb, show (4294967296 : Nat) = 2 ^ 32 from rfl]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
    (Nat.pow_le_pow_right (by decide) (by omega)))

end

end NativeRustcArm.SphincsVerifyProof
