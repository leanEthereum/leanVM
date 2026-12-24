module

public import Elf.X64.Sym
public import Elf.X64.Sym.Div

/-!
# The `chunks_mut` trampolines' arithmetic

Both trampolines compute, from the view's width `w` and length `n` and the task `t` in a register,
the task count `⌈n / w⌉` by a 64- or a 32-bit `div` (as `n | w < 2 ^ 32` or not), the chunk's
first scalar `w t`, its length `min (n - w t) w` and its address `dst + 24 w t`. Here are those
values from their symbolic forms, for any width (`GPowers.Head` has them for the width `4096`).
-/

namespace ProverAsm.Bus.X64.Products.ChunksArith

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- `⌈n / w⌉` from the quotient and the remainder. -/
theorem ceil_div (n : Nat) {w : Nat} (hw : 0 < w) :
    (n + w - 1) / w = n / w + (if n % w = 0 then 0 else 1) := by
  have hd := Nat.div_add_mod n w
  have hr := Nat.mod_lt n hw
  have e : n + w - 1 = (n % w + w - 1) + w * (n / w) := by omega
  rw [e, Nat.add_mul_div_left _ _ hw]
  split
  · rw [Nat.div_eq_of_lt (by omega)]; omega
  · rw [show (n % w + w - 1) / w = 1 from
      Nat.div_eq_of_lt_le (by omega) (by omega)]
    omega

theorem ofNat_lt {a : Nat} (ha : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [CmpOp.apply, BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- **The task count** from the quotient and the remainder by `w`. -/
theorem cnt_apply {n w : Nat} (hw : 0 < w) (hn : n < 2 ^ 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 (n / w))
        (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 (n % w)) (BitVec.ofNat 64 1) then
        BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 ((n + w - 1) / w) := by
  have hq : n / w ≤ n := Nat.div_le_self n w
  have hr : n % w < w := Nat.mod_lt n hw
  have hr' : n % w ≤ n := Nat.mod_le n w
  rw [ult_ofNat (by omega) (by decide), ceil_div n hw]
  generalize n / w = q at hq
  generalize n % w = r at hr hr'
  apply BitVec.eq_of_toNat_eq
  by_cases h0 : r = 0
  · subst h0
    rw [ite_eq_left (show decide (0 < 1) = true from rfl), ite_eq_left rfl]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (show ¬ decide (r < 1) = true by simp; omega), ite_eq_right h0]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

/-- **The 32-bit path's test**: `(n | w) >> 32 = 0`. -/
theorem shr_or_eq_zero {n w : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 n)
      (BitVec.ofNat 64 w)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = decide (n ||| w < 2 ^ 32) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, shiftCount]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  rw [show (BitVec.toNat (low .W8 (BitVec.ofNat 64 32)) &&& shiftMask .W64) = 32 from rfl]
  show ((BitVec.ofNat 64 n ||| BitVec.ofNat 64 w) >>> (32 : Nat)).toNat = (0 : BitVec 64).toNat ↔
    n ||| w < 2 ^ 32
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt hw]
  rw [Nat.shiftRight_eq_div_pow, show BitVec.toNat (0 : BitVec 64) = 0 from rfl, Nat.div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · simp at h
    · exact h
  · exact Or.inr

theorem lt_of_or_lt {n w : Nat} (h : n ||| w < 2 ^ 32) : n < 2 ^ 32 ∧ w < 2 ^ 32 :=
  ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩

theorem div64_apply {n w : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) :
    udivW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hw]

theorem div32_apply {n w : Nat} (hn : n < 2 ^ 32) (hw : w < 2 ^ 32) :
    udivW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) = BitVec.ofNat 64 (n / w) ∧
      umodW .W32 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 w) =
        BitVec.ofNat 64 (n % w) := by
  simp [udivW, umodW, UnOp.apply, toNat_low, Width.bits, Nat.mod_eq_of_lt hn,
    Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega), Nat.mod_eq_of_lt hw]

theorem low_ne_zero32 {w : Nat} (h0 : 0 < w) (hw : w < 2 ^ 32) : low .W32 (BitVec.ofNat 64 w) ≠ 0 := by
  intro h
  have := congrArg BitVec.toNat h
  rw [toNat_low] at this
  simp only [Width.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt hw] at this
  exact absurd this (by simp; omega)

theorem low_ne_zero64 {w : Nat} (h0 : 0 < w) (hw : w < 2 ^ 64) : low .W64 (BitVec.ofNat 64 w) ≠ 0 := by
  rw [low_W64]
  intro h
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
  exact absurd this (by simp; omega)

theorem mul_apply (a b : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
  exact (Nat.mul_mod a b _).symm

theorem add1_apply {t : Nat} :
    BinOp.apply .add .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]

/-- **The chunk's length**, `w t` below `n`. -/
theorem len_apply {n w t : Nat} (hn : n < 2 ^ 64) (hw : w < 2 ^ 64) (ht : w * t < n) :
    (if !(CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 n)
        (BinOp.apply .mul .W64 (BitVec.ofNat 64 w) (BitVec.ofNat 64 t))) (BitVec.ofNat 64 w)) then
        BitVec.ofNat 64 w
      else BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BinOp.apply .mul .W64 (BitVec.ofNat 64 w)
        (BitVec.ofNat 64 t))) =
      BitVec.ofNat 64 (min (n - w * t) w) := by
  rw [mul_apply]
  have hsub : BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 (w * t)) =
      BitVec.ofNat 64 (n - w * t) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show w * t < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show n - w * t < 2 ^ 64 by omega)]
    omega
  rw [hsub, ult_ofNat (by omega) hw]
  by_cases h : n - w * t < w
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte,
      Nat.min_eq_right (show w ≤ n - w * t by omega)]

/-- **The chunk's address** `dst + 24 a`, `a = w t`. -/
theorem ptr_apply (dst : BitVec 64) (a : Nat) :
    BinOp.apply .add .W64 dst (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 a)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) =
      dst + BitVec.ofNat 64 (24 * a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Width.bits]
  omega

end

end ProverAsm.Bus.X64.Products.ChunksArith
