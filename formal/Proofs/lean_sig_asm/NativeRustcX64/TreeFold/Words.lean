module

public import NativeRustcX64.TreeFold.Bytes

/-!
# The values `tree_fold`'s loop computes

The address words (`w2_val`, `w3_val`) and the branch condition (`cond_val`) of a level `z`, from
the leaf index `L` and the counter `z` as the executor's operations compute them.
-/

namespace NativeRustcX64.TreeFold

open NativeRustcX64.Sym

public section

theorem toNat_ofNat_lt' {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- Word 2 of the address: `z + 1`. -/
theorem w2_val (z : Nat) (hz : z < 2 ^ 31) :
    (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 (BitVec.ofNat 64 z) (BitVec.ofNat 64 1))).toNat =
      z + 1 := by
  simp only [UnOp.apply, BinOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.setWidth_eq]
  omega

theorem shiftCount_trunc (z : Nat) (hz : z < 32) :
    shiftCount .W64 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z)) = z := by
  have h1 : (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z)).toNat = z := by
    simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have h2 : (low .W8 (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))).toNat = z := by
    simp only [low, Width.bits, BitVec.toNat_setWidth, h1]
    omega
  unfold shiftCount
  rw [h2, shiftMask, show (0x3f : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- Word 3 of the address: `L >>> (z + 1)`. -/
theorem w3_val (L z : Nat) (hL : L < 2 ^ 32) (hz : z < 32) :
    (BinOp.apply .shr .W32 (BinOp.apply .shr .W64 (BitVec.ofNat 64 L)
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))) (BitVec.ofNat 64 1)).toNat = L >>> (z + 1) := by
  have hs : shiftCount .W32 (BitVec.ofNat 64 1) = 1 := by native_decide
  have hz' := shiftCount_trunc z hz
  simp only [BinOp.apply, ext, low, Width.bits, hs, hz', BitVec.toNat_setWidth, BitVec.setWidth_eq]
  simp only [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have e1 : L % 2 ^ 64 = L := Nat.mod_eq_of_lt (by omega)
  have e2 : L / 2 ^ z % 2 ^ 32 = L / 2 ^ z :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL)
  have e3 : L / 2 ^ z / 2 ^ 1 % 2 ^ 64 = L / 2 ^ z / 2 ^ 1 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
      (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)))
  rw [e1, e2, e3, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem bit_iff (L z : Nat) : (L >>> z &&& 1 = 0) ↔ ¬ L.testBit z := by
  have h := Nat.testBit_zero (L >>> z)
  rw [Nat.testBit_shiftRight, Nat.add_zero] at h
  rw [Nat.and_one_is_mod]
  rw [h]
  simp only [decide_eq_true_eq]
  omega

theorem pow_and_iff (L z : Nat) : (2 ^ z &&& L = 0) ↔ ¬ L.testBit z := by
  constructor
  · intro h hb
    have := congrArg (fun x => x.testBit z) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, hb, Bool.and_self, Nat.zero_testBit] at this
    simp at this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : z = j
    · subst hj; simp [h]
    · simp [hj]

/-- Bit `z` of the leaf index `L`, as the executor computes the branch condition. -/
theorem cond_val (L z : Nat) (hL : L < 2 ^ 32) (hz : z < 32) :
    CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1)
      (UnOp.apply .trunc .W32 (BitVec.ofNat 64 z))) (BitVec.ofNat 64 L)) (BitVec.ofNat 64 0) =
      decide (L >>> z &&& 1 = 0) := by
  have hz' := shiftCount_trunc z hz
  have hpow : 2 ^ z < 2 ^ 32 := Nat.pow_lt_pow_right (by native_decide) hz
  simp only [CmpOp.apply, BinOp.apply, ext, low, Width.bits, hz', BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have b64 : 2 ^ 32 < 2 ^ 64 := by native_decide
  have a1 : 1 % 2 ^ 64 * 2 ^ z % 2 ^ 64 % 2 ^ 32 = 2 ^ z := by
    have e64 : 2 ^ z % 2 ^ 64 = 2 ^ z := Nat.mod_eq_of_lt (lt_trans hpow b64)
    have e32 : 2 ^ z % 2 ^ 32 = 2 ^ z := Nat.mod_eq_of_lt hpow
    rw [Nat.one_mod_eq_one.mpr (by native_decide), Nat.one_mul, e64, e32]
  have a2 : L % 2 ^ 64 % 2 ^ 32 = L := by
    have e64 : L % 2 ^ 64 = L := Nat.mod_eq_of_lt (lt_trans hL b64)
    rw [e64, Nat.mod_eq_of_lt hL]
  have a3 : (2 ^ z &&& L) % 2 ^ 64 % 2 ^ 32 = 2 ^ z &&& L := by
    have h32 := Nat.and_lt_two_pow (2 ^ z) hL
    have e64 : (2 ^ z &&& L) % 2 ^ 64 = 2 ^ z &&& L := Nat.mod_eq_of_lt (lt_trans h32 b64)
    rw [e64, Nat.mod_eq_of_lt h32]
  rw [a1, a2, a3, bit_iff, pow_and_iff]

end

end NativeRustcX64.TreeFold
