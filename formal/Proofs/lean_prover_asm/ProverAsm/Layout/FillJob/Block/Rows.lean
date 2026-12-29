module

public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Bus.X64.Coarsen.Facts

/-!
# The fills' block closures: the rows' arithmetic as the code computes it

The block's row count (`add_neg_toNat`, the `cmov`s' `min`: `ite_ult`, `ite_not_ult`) and a row's chunk
(`chunk_off`, `24 (i / 2^14)`).
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Bus.X64.Coarsen (ult64)

@[expose] public section

/-- `x + (2^64 - s) mod 2^64` is `x - s` for `s ≤ x < 2^64`. -/
theorem add_neg_toNat {s x : Nat} (hs : s ≤ x) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 ((2 ^ 64 - s) % 2 ^ 64) + BitVec.ofNat 64 x).toNat = x - s := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (dvd_refl _),
    Nat.mod_eq_of_lt hx]
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simpa using hx
  · rw [Nat.mod_eq_of_lt (by omega : 2 ^ 64 - s < 2 ^ 64)]
    omega

theorem shr14 (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 14) = x >>> 14 := by
  simp [BinOp.apply, low, ext, shiftCount, shiftMask]

theorem mul64 (x y : BitVec 64) : BinOp.apply .mul .W64 x y = x * y := by
  simp [BinOp.apply, low, ext]

/-- **The chunk's `Vec`'s offset** in the chunks' buffer, as the code computes it: `24 (i / 2^14)`. -/
theorem chunk_off (x : BitVec 64) :
    (x >>> 14 + x >>> 14 * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = BitVec.ofNat 64 (24 * (x.toNat / 2 ^ 14)) := by
  have hx := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  omega

/-- `min` as the code's `cmov`s compute it. -/
theorem ite_ult (a b : BitVec 64) : (if CmpOp.apply .ult .W64 a b = true then a else b).toNat = min a.toNat b.toNat :=
    by
  rw [ult64]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem ite_not_ult (a b : BitVec 64) :
    (if (!CmpOp.apply .ult .W64 a b) = true then b else a).toNat = min a.toNat b.toNat := by
  rw [ult64]
  split <;> rename_i h <;> simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h <;> omega

end

end ProverAsm.Layout.FillJob.Block
