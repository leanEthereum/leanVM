module

public import Mathlib.Data.BitVec
public import Mathlib.Tactic.Ring

/-!
# `clmul`'s word arithmetic

`vpmuludq` multiplies the low dwords of two qwords; the code's 64-bit lane products are three of
them, the cross ones shifted up 32 (`mul_split`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Clmul

@[expose] public section

/-- **A 64-bit product from 32-bit ones.** -/
theorem mul_split (x y : BitVec 64) :
    x * y = (x &&& 0xffffffff#64) * (y &&& 0xffffffff#64) +
      ((((x >>> 32) &&& 0xffffffff#64) * (y &&& 0xffffffff#64) +
        (x &&& 0xffffffff#64) * ((y >>> 32) &&& 0xffffffff#64)) <<< 32) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (0xffffffff#64).toNat = 2 ^ 32 - 1 := rfl
  have ha : ∀ z : BitVec 64, (z &&& 0xffffffff#64).toNat = z.toNat % 2 ^ 32 := fun z => by
    rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hx := x.isLt
  have hy := y.isLt
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, ha, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have e1 : x.toNat / 2 ^ 32 % 2 ^ 32 = x.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  have e2 : y.toNat / 2 ^ 32 % 2 ^ 32 = y.toNat / 2 ^ 32 := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2]
  have dx := Nat.div_add_mod x.toNat (2 ^ 32)
  have dy := Nat.div_add_mod y.toNat (2 ^ 32)
  generalize x.toNat / 2 ^ 32 = xh at *
  generalize x.toNat % 2 ^ 32 = xl at *
  generalize y.toNat / 2 ^ 32 = yh at *
  generalize y.toNat % 2 ^ 32 = yl at *
  rw [← dx, ← dy]
  have : (2 ^ 32 * xh + xl) * (2 ^ 32 * yh + yl) =
      xl * yl + 2 ^ 32 * (xh * yl) + 2 ^ 32 * (xl * yh) + 2 ^ 64 * (xh * yh) := by ring
  rw [this]
  generalize xl * yl = p at *
  generalize xh * yl = q at *
  generalize xl * yh = r at *
  generalize xh * yh = t at *
  omega

end

end ProverAsm.Bus.X64.LayoutTables.Clmul
