module

public import X86.Pilot.DRdWalks
public import X86.Pilot.NC38Mul
public import X86.Pilot.EqTableSerialLanes
public import X86.Pilot.ADCallees

/-!
# `round`'s inline `F128` products

Each turn of `round`'s loop multiplies twice inline (`DRdWalks.mulR`): Karatsuba over `VPCLMULQDQ` with the first
operand's high word broadcast, then `gf2_64::reduce` through the `VPSHUFB` table (`LayerMulAdd.tV`), as `New_call_38`
does (`NC38Mul`). Lane `k` of the result is `LayerMulAdd.mulE`'s coefficient `k` (`mulR_lane`), so the pair of lanes
is `mulF128 gS` of the operands (`mulR_mulF128`).
-/

namespace X86.Pilot.DRdMul

open X86 X86.Sym X86.Pilot.LayerMulAdd X86.Pilot.DRdWalks
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

section
variable (a0 a1 bhi : Sym) (b : VSym)

def gA : VSym := .lanes4 a0 (.lit 0) (.lit 0) (.lit 0)
def gBc : VSym := .un (.broadcast 64) .W128 (.lanes4 a1 (.lit 0) (.lit 0) (.lit 0))
def gp0 : VSym := .bin (.clmul 0) .W128 (gA a0) b
def gp1 : VSym := .bin (.clmul 17) .W128 (gBc a1) b
def gp01 : VSym := .bin (.clmul 0) .W128 (.bin .xor .W128 (gA a0) (gBc a1))
  (.bin .xor .W128 b (.lanes4 bhi (.lit 0) (.lit 0) (.lit 0)))
def gd0 : VSym := .bin .xor .W128 (gp1 a1 b) (gp0 a0 b)
def gxp1 : VSym := .bin .or .W128 (.bin .addq .W128 (gp1 a1 b) (gp1 a1 b))
  (.un (.shlBytes 8) .W128 (.un (.shrq 63) .W128 (gp1 a1 b)))
def gd1 : VSym := .bin .xor .W128 (.bin .xor .W128 (gp01 a0 a1 bhi b) (gd0 a0 a1 b)) (gxp1 a1 b)
def gLo : VSym := .bin (.unpack 64 false) .W128 (gd0 a0 a1 b) (gd1 a0 a1 bhi b)
def gHi : VSym := .bin (.unpack 64 true) .W128 (gd0 a0 a1 b) (gd1 a0 a1 bhi b)
def gZ : VSym := .bin .xor .W128 (.bin .addq .W128 (gHi a0 a1 bhi b) (gHi a0 a1 bhi b)) (gHi a0 a1 bhi b)
def gR : VSym := .bin .xor .W128 (.bin .xor .W128 (.bin .xor .W128 (gLo a0 a1 bhi b)
  (.bin .shuffleBytes .W128 tV (.un (.shrq 60) .W128 (gHi a0 a1 bhi b)))) (.un (.shlq 3) .W128 (gZ a0 a1 bhi b)))
  (gZ a0 a1 bhi b)

theorem mulR_eq : mulR a0 a1 bhi b = gR a0 a1 bhi b := rfl

end

section
variable [Labels] (E : Env) (a0 a1 bhi : Sym) (b : VSym)

/-- `b`'s lanes. -/
abbrev bl (k : Nat) : BitVec 64 := (b.eval E).extractLsb' (64 * k) 64

theorem gr_red {k : Nat} (hk : k < 2) :
    ((gR a0 a1 bhi b).eval E).extractLsb' (64 * k) 64 =
      red64 (((gLo a0 a1 bhi b).eval E).extractLsb' (64 * k) 64)
        (((gHi a0 a1 bhi b).eval E).extractLsb' (64 * k) 64) := by
  rw [gR, xor128 _ _ _ hk, xor128 _ _ _ hk, xor128 _ _ _ hk, shl128 _ _ hk, shuf128 _ _ hk, gZ, xor128 _ _ _ hk,
    add128 _ _ hk, red_vec]
  ac_rfl

theorem gd0_lane {q : Nat} (hq : q < 2) :
    ((gd0 a0 a1 b).eval E).extractLsb' (64 * q) 64 =
      (karD0 (a0.eval E) (a1.eval E) (bl E b 0) (bl E b 1)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [gd0, gp0, gp1, gA, gBc, bl, karD0, VSym.eval, VBin.apply, VUn.apply, Sym.eval,
    BitVec.extractLsb'_xor]
  all_goals lane_simp
  all_goals ac_rfl

theorem gd1_lane (hb : bhi.eval E = bl E b 1) {q : Nat} (hq : q < 2) :
    ((gd1 a0 a1 bhi b).eval E).extractLsb' (64 * q) 64 =
      (karD1 (a0.eval E) (a1.eval E) (bl E b 0) (bl E b 1)).extractLsb' (64 * q) 64 := by
  simp only [bl, Nat.mul_one] at hb
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [gd1, gd0, gxp1, gp0, gp1, gp01, gA, gBc, bl, karD1, karD0, VSym.eval, VBin.apply,
    VUn.apply, Sym.eval, BitVec.extractLsb'_xor]
  all_goals lane_simp
  · simp only [hb]; rw [lo_shl1]; ac_rfl
  · simp only [hb]; rw [hi_shl1]; ac_rfl

/-- **The product**: lane `k` of `mulR` is coefficient `k` of `a` times `b`. -/
theorem mulR_lane (hb : bhi.eval E = bl E b 1) {k : Nat} (hk : k < 2) :
    ((mulR a0 a1 bhi b).eval E).extractLsb' (64 * k) 64 = mulE (a0.eval E) (a1.eval E) (bl E b 0) (bl E b 1) k := by
  rw [mulR_eq, gr_red _ _ _ _ _ hk, gLo, gHi, unlo128 _ _ _ hk, unhi128 _ _ _ hk]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have e0 := gd0_lane E a0 a1 b (q := 0) (by decide)
    have e1 := gd0_lane E a0 a1 b (q := 1) (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [↓reduceIte, mulE, kar]
    rw [e0, e1]
  · have e0 := gd1_lane E a0 a1 bhi b hb (q := 0) (by decide)
    have e1 := gd1_lane E a0 a1 bhi b hb (q := 1) (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, mulE, kar]
    rw [e0, e1]

/-- **As `mulF128 gS`**: the lanes of `mulR` are those of the product of `a = a1 a0` and `b`'s low 128 bits. -/
theorem mulR_mulF128 (hb : bhi.eval E = bl E b 1) {k : Nat} (hk : k < 2) :
    ((mulR a0 a1 bhi b).eval E).extractLsb' (64 * k) 64 =
      (X86.Model.mulF128 ADCallees.gS (X86.Model.pair (a1.eval E) (a0.eval E))
        (X86.Model.pair (bl E b 1) (bl E b 0))).extractLsb' (64 * k) 64 := by
  rw [mulR_lane E a0 a1 bhi b hb hk, EqTableSerial.mulF128_lane ADCallees.gS _ _ EqTableSerial.gSpill_ok hk]
  simp only [X86.Model.pair, BitVec.extractLsb'_append64_lo, BitVec.extractLsb'_append64_hi]

end

end

end X86.Pilot.DRdMul
