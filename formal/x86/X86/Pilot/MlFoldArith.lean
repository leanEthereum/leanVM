module

public import X86.Pilot.MlFoldKit

/-!
# `multilinear::fold`: the walks' arithmetic as numbers
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym
open X86.Pilot.LayerMulAdd (ev4)

@[expose] public section

theorem shr1_eval (x : BitVec 64) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (x.toNat / 2) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 1) = 1 from rfl]
  apply BitVec.eq_of_toNat_eq
  rw [show x.ushiftRight 1 = x >>> 1 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := x.isLt
  rw [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  omega

theorem shl_eval (x : BitVec 64) (s : Nat) (hs : shiftCount .W64 (BitVec.ofNat 64 s) = s) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 s) = BitVec.ofNat 64 (x.toNat * 2 ^ s) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]

theorem add_eval (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem sub_eval (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem umod64_eval (x y : BitVec 64) : BinOp.apply .umod .W64 x y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) x.isLt)]

theorem umod32_eval (x y : BitVec 64) (hx : x.toNat < 2 ^ 32) (hy : y.toNat < 2 ^ 32) :
    BinOp.apply .umod .W32 (UnOp.apply .trunc .W32 x) y = BitVec.ofNat 64 (x.toNat % y.toNat) := by
  simp only [BinOp.apply, UnOp.apply]
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, BitVec.toNat_setWidth, BitVec.toNat_umod, BitVec.toNat_ofNat, Width.bits]
  simp only [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (show x.toNat < 2 ^ 64 by omega)]

theorem two_eval (x : BitVec 64) : x + x = BitVec.ofNat 64 (2 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem ult_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eq_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h
    simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h (by
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this)
    simp [hne, h]

theorem ofNat_toNat64 (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

/-- `n - n % w2`, the whole pairs' words. -/
theorem sub_mod (n w2 : Nat) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 (n % w2) = BitVec.ofNat 64 (n / w2 * w2) := by
  have h4 : n % w2 + n / w2 * w2 = n := by rw [Nat.mul_comm]; exact Nat.mod_add_div n w2
  generalize n / w2 * w2 = P at h4 ⊢
  generalize n % w2 = r at h4 ⊢
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn]
    omega)]
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem sub_nat (a b : Nat) (ha : a < 2 ^ 64) (hb : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ha]
    exact hb)]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega)]

theorem add_nat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem neg_nat (j : Nat) : BitVec.ofNat 64 0 - BitVec.ofNat 64 j - BitVec.ofNat 64 1 =
    BitVec.ofNat 64 0 - BitVec.ofNat 64 (j + 1) := by
  rw [BitVec.sub_sub, add_nat]

theorem loIx_eq (m : MachineData) {p j : Nat} (hj : j < wOf m) : loIx m (p * wOf m + j) = 2 * wOf m * p + j := by
  have hw : 0 < wOf m := by omega
  unfold loIx
  rw [show p * wOf m + j = j + wOf m * p by rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ hw,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]

theorem cond_iff (P w2 : Nat) (hw : 0 < w2) : (w2 < P * w2 ∨ w2 = P * w2) ↔ 1 ≤ P := by
  constructor
  · rintro (h | h)
    · rcases Nat.eq_zero_or_pos P with h0 | h0
      · rw [h0, Nat.zero_mul] at h; omega
      · exact h0
    · rcases Nat.eq_zero_or_pos P with h0 | h0
      · rw [h0, Nat.zero_mul] at h; omega
      · exact h0
  · intro hP
    have := Nat.le_mul_of_pos_left w2 hP
    omega

theorem cV_eval [Labels] (m : MachineData) (E : Env) (h0 : E.vars 0 = t0Of m) (h1 : E.vars 1 = t1Of m) :
    cV.eval E = c5Val m := by
  show VBin.apply (.unpack 64 false) .W128 ((VSym.lanes4 (.var 0) (.lit 0) (.lit 0) (.lit 0)).eval E)
    ((VSym.lanes4 (.var 1) (.lit 0) (.lit 0) (.lit 0)).eval E) = _
  rw [ev4, ev4]
  show VBin.apply _ _ (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ E.vars 0)).zeroExtend 512)
    (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ E.vars 1)).zeroExtend 512) = _
  rw [h0, h1]
  rfl

theorem c2V_eval [Labels] (m : MachineData) (E : Env) (h0 : E.vars 0 = t0Of m) (h1 : E.vars 1 = t1Of m) :
    c2V.eval E = c6Val m := by
  show VBin.apply .xor .W128 (cV.eval E) ((VSym.lanes4 (.var 1) (.lit 0) (.lit 0) (.lit 0)).eval E) = _
  rw [cV_eval m E h0 h1, ev4]
  show VBin.apply _ _ _ (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ E.vars 1)).zeroExtend 512) =
    _
  rw [h1]
  rfl

end

end X86.Pilot.MlFold
