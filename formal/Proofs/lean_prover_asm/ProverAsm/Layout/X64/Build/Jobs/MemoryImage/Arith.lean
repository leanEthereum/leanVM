module

public import Elf.X64.Sym.Lemmas
public import Mathlib.Tactic.Ring
public import Mathlib.Data.BitVec
public import Elf.X64.Sym.Bytes

/-!
# The memory image's closure: the arithmetic of its values

The 64-bit operations the closure's walks leave in its values, on the numbers they stand for: the
shifts and the `or` of a block's words (`shl_ofNat`, `or7`), the page index (`shr16`), a cell's
index in its page (`bzhi16`), a line's alignment to `64` bytes (`and_m64`), the tail copy's length
test (`tailE`).
-/

namespace ProverAsm.Layout.X64.Build.Jobs.MemoryImage

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem and_m64 (n : Nat) (h : n < 2 ^ 64) : (n &&& (2 ^ 64 - 64)) = n / 64 * 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show 2 ^ 64 - 64 = (2 ^ 58 - 1) <<< 6 from rfl, show n / 64 * 64 = (n >>> 6) <<< 6 by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow],
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h6 : 6 ≤ i
  · rw [Nat.add_sub_cancel' h6]
    by_cases h64 : i < 64
    · simp [h6, show i - 6 < 58 by omega]
    · have : n < 2 ^ i := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega))
      simp [h6, show ¬ i - 6 < 58 by omega, Nat.testBit_lt_two_pow this]
  · simp [h6]

/-- A 64-bit value rounded down to `64`. -/
theorem toNat_and_m64 (x : BitVec 64) :
    (BinOp.apply .and .W64 x (BitVec.ofNat 64 18446744073709551552)).toNat = x.toNat / 64 * 64 := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.toNat_and, show (BitVec.ofNat 64 18446744073709551552).toNat = 2 ^ 64 - 64 from rfl]
  exact and_m64 _ x.isLt

theorem shl_ofNat {t s : Nat} (h : t * 2 ^ s < 2 ^ 64) (hc : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 s) = BitVec.ofNat 64 (t * 2 ^ s) := by
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : t < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)) h
  rw [Nat.mod_eq_of_lt this]

theorem or7 {t : Nat} (h : t * 1024 + 7 < 2 ^ 64) :
    BinOp.apply .or .W64 (BitVec.ofNat 64 (t * 1024)) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (t * 1024 + 7) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  have e : t * 1024 = t <<< 10 := by rw [Nat.shiftLeft_eq]
  have h1 : (BitVec.ofNat 64 (t * 1024)).toNat = t * 1024 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) h)
  have h3 : (BitVec.ofNat 64 (t * 1024 + 7)).toNat = t * 1024 + 7 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  rw [BitVec.toNat_or, h1, h3, e]
  exact (Nat.shiftLeft_add_eq_or_of_lt (b := 7) (by decide) t).symm

/-- `x + n` as the walks write it, `lit n + x` or `x + lit n`. -/
theorem add_lit (x : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 n) x = x + BitVec.ofNat 64 n ∧
      BinOp.apply .add .W64 x (BitVec.ofNat 64 n) = x + BitVec.ofNat 64 n := by
  simp only [BinOp.apply, low_W64, ext_W64]
  exact ⟨BitVec.add_comm (BitVec.ofNat 64 n) x, trivial⟩

/-- `- 8192` and `- 64` as the walks write them. -/
theorem lit_m8192 : BitVec.ofNat 64 18446744073709543424 = -BitVec.ofNat 64 8192 := by decide
theorem lit_m64 : BitVec.ofNat 64 18446744073709551552 = -BitVec.ofNat 64 64 := by decide

/-- The page log's byte, `16`, zero-extended. -/
theorem zext16 : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 16) = BitVec.ofNat 64 16 := by decide

theorem shr16 {n : Nat} (h : n < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (n / 65536) := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 16) = 16 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h)]

/-- The page log's mask, `16 & 63`. -/
theorem plMask16 : BinOp.apply .and .W32 (UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 16)) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 16 := by decide

theorem bzhi16 (n : Nat) :
    BinOp.apply .bzhi .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 16) = BitVec.ofNat 64 (n % 65536) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [show (low .W8 (BitVec.ofNat 64 16)).toNat = 16 from rfl, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 16 ∣ 2 ^ 64)]
  rfl

/-- An index below `2 ^ 16` passes the check `ja 65535`. -/
theorem le65535 (n : Nat) (h : n < 65536) :
    (!(CmpOp.apply .ult .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 65535)) &&
      !(CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 65535))) = false := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 65535 < 2 ^ 64)]
  by_cases h' : n < 65535
  · simp [h']
  · have : n = 65535 := by omega
    subst this; decide

/-- `a ≤ b` as the walks test it (`jbe`). -/
theorem ule_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) ||
      CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (a ≤ b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have e : (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
    · intro h; rw [h]
  rw [e]
  by_cases h : a < b
  · simp [h, Nat.le_of_lt h]
  · by_cases h' : a = b
    · simp [h']
    · simp [h, h']; omega

/-- **A line's first 64-byte boundary**: `(D + 63) & -64` of its first byte `D = col + lo` is `D` plus the
distance to it. -/
theorem al_eq (col : BitVec 64) (lo : Nat) (hD : (col + BitVec.ofNat 64 lo).toNat + 64 ≤ 2 ^ 64) :
    BinOp.apply .and .W64 (BinOp.apply .add .W64 col (BitVec.ofNat 64 (lo + 63))) (BitVec.ofNat 64 18446744073709551552)
        =
      col + BitVec.ofNat 64 lo + BitVec.ofNat 64 ((64 - (col + BitVec.ofNat 64 lo).toNat % 64) % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_m64]
  have e : BinOp.apply .add .W64 col (BitVec.ofNat 64 (lo + 63)) = col + BitVec.ofNat 64 lo + BitVec.ofNat 64 63 := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  generalize col + BitVec.ofNat 64 lo = D at *
  rw [toNat_add_ofNat D 63 (by omega), toNat_add_ofNat D _ (by omega)]
  omega

/-- The non-temporal copy's test: bit `64` of `64 - h`, in 8 bits, is clear exactly when `h ≠ 0`. -/
theorem ntC_eval : ∀ h < 64, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 (64 - h)) (BitVec.ofNat 64 64))
    (BitVec.ofNat 64 0) = decide (h ≠ 0) := by decide

/-- The tail's count, `(64 - h) & 63`: what is left after the first copies. -/
theorem tLen_eval : ∀ h < 64, BinOp.apply .and .W32 (BitVec.ofNat 64 (64 - h)) (BitVec.ofNat 64 63) =
    BitVec.ofNat 64 (64 - if h = 0 then 64 else h) := by decide

/-- A 64-bit sum truncated to 32 bits is the 32-bit sum. -/
theorem trunc_add32 (a b : BitVec 64) : UnOp.apply .trunc .W32 (BinOp.apply .add .W64 a b) = BinOp.apply .add .W32 a
    b := by
  simp only [UnOp.apply, BinOp.apply, ext_W64, low, Width.bits, BitVec.setWidth_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

/-- `64 - h` as the walks compute it. -/
theorem sub64 (D : BitVec 64) {h : Nat} (hh : h ≤ 64) :
    BitVec.ofNat 64 64 + (D - (D + BitVec.ofNat 64 h)) = BitVec.ofNat 64 (64 - h) := by
  have e : BitVec.ofNat 64 64 = BitVec.ofNat 64 (64 - h) + BitVec.ofNat 64 h := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hh]
  rw [e]
  generalize BitVec.ofNat 64 (64 - h) = A
  generalize BitVec.ofNat 64 h = B
  ring

/-- **The tail copy's test**: bit `64` of the line's end less its first aligned byte, in 32 bits,
is set when the line starts aligned (`h = 0`). -/
theorem tailE (col A : BitVec 64) (lo h : Nat) (hh : h < 64) (hlo : lo + 64 < 2 ^ 64)
    (hA : A = col + BitVec.ofNat 64 (lo + h)) :
    BinOp.apply .and .W32 (BinOp.apply .sub .W32 (BinOp.apply .add .W32 col (BitVec.ofNat 64 (lo + 64))) A)
      (BitVec.ofNat 64 64) = if h = 0 then BitVec.ofNat 64 64 else 0 := by
  have key : BinOp.apply .sub .W32 (BinOp.apply .add .W32 col (BitVec.ofNat 64 (lo + 64))) A =
      BitVec.ofNat 64 (64 - h) := by
    subst hA
    simp only [BinOp.apply, ext, low, Width.bits]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := col.isLt
    rw [Nat.mod_eq_of_lt (show lo + h < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show lo + 64 < 2 ^ 64 by omega)]
    omega
  have e : ∀ v : Nat, v ≤ 64 → BinOp.apply .and .W32 (BitVec.ofNat 64 v) (BitVec.ofNat 64 64) =
      if v = 64 then BitVec.ofNat 64 64 else 0 := by decide
  rw [key, e _ (by omega)]
  by_cases h0 : h = 0
  · simp [h0]
  · simp [h0]; omega

end

end ProverAsm.Layout.X64.Build.Jobs.MemoryImage
