module

public import Elf.X64.Sym
public import Mathlib.Data.BitVec
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Bit facts for `Stage::fill`'s entry

- `xor_lane`: rustc computes lane `k`'s offset `-(8 octet + k + 1)` (`1 ≤ k ≤ 6`) as
  `(2^61 - 1 - k) ^^^ 8 octet`, which is it once multiplied by 8;
- `lowByte_*`: the low byte of the 8-bit operations the entry uses to gather the lanes' padding bits
  (`setb`, `shlb`, `orb`, `addb`, `movzbl`): a merge into a register's low byte is that byte.
-/

namespace ProverX64V3Clmul.Ntt.Fill

open NativeRustcX64 NativeRustcX64.Sym

public section

theorem not_eq_neg_sub (z : BitVec 64) : ~~~z = -z - 1 := by
  rw [BitVec.neg_eq_not_add, show (1#64 : BitVec 64) = 1 from rfl]
  ring

theorem xor_eq_add_of_and {a b : BitVec 64} (h : a &&& b = 0#64) : a ^^^ b = a + b := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  ext i hi
  have := congrArg (fun v : BitVec 64 ↦ v[i]) h
  simp only [BitVec.getElem_and, BitVec.getElem_zero] at this
  simp only [BitVec.getElem_xor, BitVec.getElem_or]
  rcases Bool.eq_false_or_eq_true a[i] with ha | ha <;> rcases Bool.eq_false_or_eq_true b[i] with hb | hb <;>
    simp_all

/-- **Lane `k`'s offset**, as rustc computes it, times 8. -/
theorem xor_lane (x : BitVec 64) {k : Nat} (hk : k < 8) :
    (BitVec.ofNat 64 (2 ^ 61 - 1 - k) ^^^ x * 8#64) * 8#64 = -(x * 8#64 + BitVec.ofNat 64 (k + 1)) * 8#64 := by
  have hD : BitVec.ofNat 64 (2 ^ 61 - 1 - k) = ~~~BitVec.ofNat 64 (2 ^ 64 - 2 ^ 61 + k) := by
    interval_cases k <;> decide
  have hS : BitVec.ofNat 64 (2 ^ 64 - 2 ^ 61 + k) <<< 3 = BitVec.ofNat 64 (8 * k) := by
    interval_cases k <;> decide
  have h8 : ∀ v : BitVec 64, v * 8#64 = v <<< 3 := fun v ↦ by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  have hand : BitVec.ofNat 64 (8 * k) &&& x <<< 6 = 0#64 := by
    ext i hi
    simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_zero]
    by_cases h6 : i < 6
    · simp [h6]
    · have : (8 * k).testBit i = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
        omega)
      rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, this]
      simp
  have hE : (BitVec.ofNat 64 (2 ^ 64 - 2 ^ 61 + k) ^^^ x * 8#64) * 8#64 =
      BitVec.ofNat 64 (8 * k) + x <<< 6 := by
    rw [h8, BitVec.shiftLeft_xor_distrib, hS, h8, ← BitVec.shiftLeft_add, xor_eq_add_of_and hand]
  have hk1 : BitVec.ofNat 64 (8 * k) + 8#64 = BitVec.ofNat 64 (k + 1) * 8#64 := by
    interval_cases k <;> decide
  have hx6 : x <<< 6 = x * 8#64 * 8#64 := by
    rw [h8, h8, ← BitVec.shiftLeft_add]
  rw [hD, BitVec.not_def, BitVec.xor_assoc, ← BitVec.not_def, not_eq_neg_sub]
  calc (-(BitVec.ofNat 64 (2 ^ 64 - 2 ^ 61 + k) ^^^ x * 8#64) - 1) * 8#64
      = -((BitVec.ofNat 64 (2 ^ 64 - 2 ^ 61 + k) ^^^ x * 8#64) * 8#64) - 8#64 := by ring
    _ = -(BitVec.ofNat 64 (8 * k) + 8#64) - x <<< 6 := by rw [hE]; ring
    _ = _ := by rw [hk1, hx6]; ring

/-! ## The low byte of 8-bit operations -/

theorem low8_ext (v : BitVec 8) : low .W8 (ext .W8 v) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_low, toNat_ext]
  exact Nat.mod_eq_of_lt v.isLt

/-- A merge into a register's low byte (an 8-bit write): its low byte is the byte written. -/
theorem low8_merge (a b : BitVec 64) : low .W8 (BinOp.apply .merge .W8 a b) = low .W8 b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi8 : i < 8 := hi
  simp only [BinOp.apply, low, BitVec.replaceLow, BitVec.getLsbD_setWidth]
  have h := BitVec.getLsbD_append (x := (a.drop 8)) (y := b.setWidth 8) (i := i)
  simp only [hi8, decide_true, Bool.true_and, ite_true] at h ⊢
  simp only [Width.bits] at h ⊢
  rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getLsbD_eq_getElem hi8] at h
  simp [show i < 64 by omega]
  rw [h]
  simp [show i < 64 by omega]

theorem low8_or (a b : BitVec 64) : low .W8 (BinOp.apply .or .W8 a b) = low .W8 a ||| low .W8 b := by
  simp only [BinOp.apply, low8_ext]

theorem low8_add (a b : BitVec 64) : low .W8 (BinOp.apply .add .W8 a b) = low .W8 a + low .W8 b := by
  simp only [BinOp.apply, low8_ext]

theorem low8_shl (a : BitVec 64) {n : Nat} (hn : n < 8) :
    low .W8 (BinOp.apply .shl .W8 a (BitVec.ofNat 64 n)) = low .W8 a <<< n := by
  have hc : shiftCount .W8 (BitVec.ofNat 64 n) = n := by
    interval_cases n <;> decide
  simp only [BinOp.apply, low8_ext, hc]

theorem low8_trunc32 (a : BitVec 64) : low .W8 (UnOp.apply .trunc .W32 a) = low .W8 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, toNat_low, toNat_ext]
  rw [show Width.W8.bits = 8 from rfl, show Width.W32.bits = 32 from rfl, Nat.mod_mod_of_dvd _ (by decide)]

theorem low8_zext (a : BitVec 64) : low .W8 (UnOp.apply (.zext .W8) .W32 a) = low .W8 a := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, toNat_low, toNat_ext, BitVec.toNat_setWidth]
  rw [show Width.W8.bits = 8 from rfl, show Width.W32.bits = 32 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide : 2 ^ 8 ≤ 2 ^ 32)),
    Nat.mod_mod]

/-- A `setb` byte, `0` or `1`. -/
theorem low8_bit (b : Bool) :
    low .W8 (UnOp.apply (.bytes 0 1) .W64 (if b then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) =
      if b then 1#8 else 0#8 := by
  cases b <;> decide

end

end ProverX64V3Clmul.Ntt.Fill
