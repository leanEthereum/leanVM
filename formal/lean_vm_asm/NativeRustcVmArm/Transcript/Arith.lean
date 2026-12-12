module

public import NativeRustcVmArm.Transcript.Glue

/-!
# The arithmetic of the transcript's blocks

What the executor's operations compute on the values the transcript's functions handle:
`ubfm x, k, 63` is `x >>> k` (`evalUBFM_lsr`), `ubfm x, 63, 62` is `x <<< 1` (`evalUBFM_lsl1`); an
index register scaled by `8` in an address (`memExtend3_toNat`).
-/

namespace NativeRustcVmArm.Transcript

open NativeRustcArm NativeRustcArm.Sym

public section

theorem toNat_take' {w : Nat} (x : BitVec w) (n : Nat) : (x.take n).toNat = x.toNat % 2 ^ n := by
  simp [BitVec.take, BitVec.extractLsb'_toNat]

/-- `ubfm x, k, 63` (`lsr x, #k`). -/
theorem evalUBFM_lsr (x : BitVec 64) {k : Nat} (hk : k < 64) :
    (evalUBFM (w := .W64) x k 63 : BitVec 64) = x >>> k := by
  have hb : RegWidth.W64.bits = 64 := rfl
  apply BitVec.eq_of_toNat_eq
  simp only [evalUBFM, hb, Nat.mod_eq_of_lt hk, show 63 % 64 = 63 from rfl,
    show 63 ≥ k from by omega, ↓reduceIte, BitVec.toNat_setWidth, toNat_take',
    BitVec.toNat_ushiftRight]
  have h1 : x.toNat >>> k < 2 ^ (63 - k + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show 63 - k + 1 + k = 64 by omega]
    exact x.isLt
  have h2 : 2 ^ (63 - k + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

/-- `ubfm x, 63, 62` (`lsl x, #1`): twice `x`, modulo `2 ^ 64`. -/
theorem evalUBFM_lsl1_toNat (x : BitVec 64) :
    (evalUBFM (w := .W64) x 63 62 : BitVec 64).toNat = 2 * x.toNat % 2 ^ 64 := by
  have hb : RegWidth.W64.bits = 64 := rfl
  simp only [evalUBFM, hb, show 63 % 64 = 63 from rfl, show 62 % 64 = 62 from rfl,
    show ¬ (62 ≥ 63) from by omega, ↓reduceIte, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    toNat_take']
  rw [show 64 - 63 = 1 from rfl, Nat.shiftLeft_eq]
  have := x.isLt
  simp only [Nat.reducePow, Nat.reduceAdd] at this ⊢
  omega

/-- An index scaled by `8` (`[xn, xm, lsl #3]`). -/
theorem memExtend3_toNat (x : BitVec 64) :
    (BitVec.ofInt 64 (x.apply_mem_extend ⟨.UXTX, .E3⟩)).toNat = x.toNat * 8 % 2 ^ 64 := by
  simp only [BitVec.apply_mem_extend, BitVec.unsigned]
  rw [Int.shiftLeft_eq, BitVec.toNat_ofInt]
  push_cast
  omega

end

end NativeRustcVmArm.Transcript
