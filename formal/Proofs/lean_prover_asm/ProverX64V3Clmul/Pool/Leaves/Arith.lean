module

public import Elf.X64.Sym.LinSound
public import ProverAsm.Model.Bus.Leaves.Build

/-!
# `build_leaves`' trampoline: the values its code computes

The executor's operations on words that hold numbers below `2 ^ 64`, as numbers: a task's rows
(`rows_eval`), its chunks (`nch_eval`), its chunk's length (`len_eval`), a block's live rows
(`live_eval`), the quarters and sixteenths of a length.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Lin

public section

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ult_ofNat' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, toNat_ofNat_lt ha, toNat_ofNat_lt hb]

theorem eq_ofNat' {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun he ↦ h (by
      have := congrArg BitVec.toNat he
      rwa [toNat_ofNat_lt ha, toNat_ofNat_lt hb] at this)
    simp [h, this]

theorem sub_ofNat {a b : Nat} (h : a ≤ b) (hb : b < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) = BitVec.ofNat 64 (b - a) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hb, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  show (2 ^ 64 - a + b) % 2 ^ 64 = b - a
  omega

theorem add_ofNat {a b : Nat} :
    BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a + b) := by
  rw [add_apply, BitVec.ofNat_add]

theorem mul_ofNat {a b : Nat} :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a * b) := by
  rw [mul_apply, BitVec.ofNat_mul]

theorem shr_ofNat {a k : Nat} (ha : a < 2 ^ 64) (hk : k < 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 k) = BitVec.ofNat 64 (a / 2 ^ k) := by
  rw [shr_apply _ hk]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt ha, Nat.shiftRight_eq_div_pow,
    toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem and_mod_ofNat {a k : Nat} (ha : a < 2 ^ 64) (hk : k ≤ 32) :
    BinOp.apply .and .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 (2 ^ k - 1)) = BitVec.ofNat 64 (a % 2 ^ k) := by
  have hk' : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  rw [and32_apply _ (by have := Nat.one_le_two_pow (n := k); omega)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt ha, toNat_ofNat_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
    toNat_ofNat_lt (by have := Nat.mod_lt a (Nat.two_pow_pos k); omega)]

/-- **A task's rows**, `stop - start` saturating. -/
theorem rows_eval {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 a) then BitVec.ofNat 64 0
      else BinOp.apply .sub .W64 (BitVec.ofNat 64 b) (BitVec.ofNat 64 a)) = BitVec.ofNat 64 (b - a) := by
  rw [ult_ofNat' hb ha]
  by_cases h : b < a
  · rw [ite_eq_left (by simpa using h)]; congr 1; omega
  · rw [ite_eq_right (by simpa using h), sub_ofNat (by omega) hb]

/-- **A chunk's length**, `min rows 2048`. -/
theorem len_eval {r : Nat} (hr : r < 2 ^ 64) :
    (if CmpOp.apply .ult .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 2048) then BitVec.ofNat 64 r
      else BitVec.ofNat 64 2048) = BitVec.ofNat 64 (min ProverAsm.Model.Bus.Leaves.chunk r) := by
  rw [ult_ofNat' hr (by decide)]
  by_cases h : r < 2048
  · rw [ite_eq_left (by simpa using h)]; congr 1; show r = min 2048 r; omega
  · rw [ite_eq_right (by simpa using h)]; congr 1; show 2048 = min 2048 r; omega

/-- **A task's chunks**, `⌈rows / 2048⌉`. -/
theorem nch_eval {r : Nat} (h0 : 0 < r) (hr : r < 2 ^ 64) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (BitVec.ofNat 64 r)
      (BitVec.ofNat 64 11)) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.apply .ult .W64 (BinOp.apply .and .W32 (BitVec.ofNat 64 r) (BitVec.ofNat 64 2047))
        (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) =
      BitVec.ofNat 64 ((r + ProverAsm.Model.Bus.Leaves.chunk - 1) / ProverAsm.Model.Bus.Leaves.chunk) := by
  rw [shr_ofNat hr (by decide), show (2047 : Nat) = 2 ^ 11 - 1 from rfl, and_mod_ofNat hr (by decide),
    ult_ofNat' (by omega) (by decide)]
  have hq : r / 2 ^ 11 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hr
  have e1 : BinOp.apply .sub .W64 (BitVec.ofNat 64 (r / 2 ^ 11)) (BitVec.ofNat 64 18446744073709551615) =
      BitVec.ofNat 64 (r / 2 ^ 11 + 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt hq, toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega)]
    show (2 ^ 64 - 18446744073709551615 + r / 2 ^ 11) % 2 ^ 64 = r / 2 ^ 11 + 1
    omega
  rw [e1]
  show _ = BitVec.ofNat 64 ((r + 2048 - 1) / 2048)
  by_cases hm : r % 2 ^ 11 < 1
  · rw [ite_eq_left (by simpa using hm), sub_ofNat (by omega) (by omega)]
    congr 1; omega
  · rw [ite_eq_right (by simpa using hm), sub_ofNat (by omega) (by omega)]
    congr 1; omega

end

end ProverX64V3Clmul.Pool.Leaves
