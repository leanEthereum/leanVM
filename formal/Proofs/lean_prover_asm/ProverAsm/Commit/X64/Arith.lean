module

public import Elf.X64.Sym.Basic
public import Elf.X64.Sym.Lemmas

/-!
# The machine's arithmetic, on numbers that do not wrap

The values of the operations the Merkle builder's walks compute: shifts by a count below 64 (`shr_toNat`,
a 32-bit mask by 63, `and63`), `bsr` (`bsr_toNat`: the base-2 logarithm of a nonzero value), the low 32
bits (`trunc32`), sums, differences, the shifts left by 4 and 5, and the comparisons (`ult_toNat`,
`eq_toNat`).
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

theorem shiftCount_lt {y : BitVec 64} (hy : y.toNat < 64) : shiftCount .W64 y = y.toNat := by
  unfold shiftCount shiftMask
  rw [toNat_low, show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Width.bits]
  omega

/-- A 64-bit logical right shift by a count below 64. -/
theorem shr_toNat (x : BitVec 64) {y : BitVec 64} (hy : y.toNat < 64) :
    (BinOp.apply .shr .W64 x y).toNat = x.toNat >>> y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount_lt hy]
  exact BitVec.toNat_ushiftRight x _

/-- The low 32 bits of a value below `2^32`. -/
theorem trunc32 {x : BitVec 64} (hx : x.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
  omega

/-- A 32-bit mask by `63` of a value below 64. -/
theorem and63 {x : BitVec 64} (hx : x.toNat < 64) :
    BinOp.apply .and .W32 (UnOp.apply .trunc .W32 x) (BitVec.ofNat 64 63) = x := by
  rw [trunc32 (by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, ext, low, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat,
    Width.bits]
  rw [show (63 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `bsr` of a nonzero value: its base-2 logarithm. -/
theorem bsr_toNat {x : BitVec 64} (hx : x ≠ 0) : (UnOp.apply .bsr .W64 x).toNat = Nat.log2 x.toNat := by
  simp only [UnOp.apply, low_W64, ext_W64]
  have hlt : x.clz.toNat < 64 := by
    have := (BitVec.clz_lt_iff_ne_zero (x := x)).mpr hx
    exact this
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
  have hl : Nat.log2 x.toNat = 63 - x.clz.toNat := by
    apply Nat.le_antisymm
    · have := (Nat.log2_lt hx0).mpr (show x.toNat < 2 ^ (64 - x.clz.toNat) from h2)
      omega
    · exact (Nat.le_log2 hx0).mpr h1
  rw [hl, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hb : (Width.W64.bits - 1) % 2 ^ 64 = 63 := rfl
  rw [hb]
  omega

/-- A sum below `2^64`. -/
theorem add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (BinOp.apply .add .W64 x y).toNat = x.toNat + y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

/-- A difference that does not wrap. -/
theorem sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub]
  omega

/-- A shift left by 5 that does not wrap. -/
theorem shl5_toNat {x : BitVec 64} (h : 32 * x.toNat < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 5)).toNat = 32 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 5) = 5 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A shift left by 4 that does not wrap. -/
theorem shl4_toNat {x : BitVec 64} (h : 16 * x.toNat < 2 ^ 64) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 4)).toNat = 16 * x.toNat := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A 64-bit `<`. -/
theorem ult_toNat (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

/-- A 64-bit `==`. -/
theorem eq_toNat (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]

end

end ProverAsm.Commit.X64
