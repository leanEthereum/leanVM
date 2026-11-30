module

public import X86.Auto.Lin

/-!
# `Source::write`: `rows.len() / BITS` as the binary computes it (`mulx` of `len >> 6` by a magic number)
-/

namespace X86.Auto.WrM

open X86 X86.Sym X86.Auto

@[expose] public section

theorem magic1600_nat (y : Nat) (hy : y < 2 ^ 58) : 737869762948382065 * y / 2 ^ 64 = y / 25 := by
  omega

/-- **`rows.len() / 1600`**: the high word of `(len >> 6) * 737869762948382065`. -/
theorem ap_magic1600 (x : BitVec 64) : (BinOp.apply .mulhi .W64 (BitVec.ofNat 64 737869762948382065)
    (BinOp.apply .shr .W64 x (BitVec.ofNat 64 6))).toNat = x.toNat / 1600 := by
  rw [mulhi_nat]
  have hs : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 6)).toNat = x.toNat / 64 := by
    simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lit]
    rw [show x.ushiftRight (6 % 64) = x >>> (6 % 64) from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hx := x.isLt
  rw [hs, BitVec.toNat_ofNat, show 737869762948382065 % 2 ^ 64 = 737869762948382065 from rfl,
    magic1600_nat _ (by omega)]
  omega

end

end X86.Auto.WrM
