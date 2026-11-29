module

public import X86.Pilot.LayerMulAdd

/-!
# `New_call_38`'s inline `F128` product

The task of `multilinear::eq_table` multiplies `A[i >> 10]` (its words in R11 and RBX) by `B[i mod |B|]` (16 bytes
at region 1) inline: Karatsuba over `VPCLMULQDQ`, the high word broadcast, then `gf2_64::reduce` through the
`VPSHUFB` table `.LCPI305_0` (`LayerMulAdd.tV`). Lane `k` of the stored vector is `LayerMulAdd.mulE`'s coefficient
`k`, the committed model (`red64` of `kar`, `LiftLemmas.mulE_kar`).
-/

namespace X86.Pilot.NC38Mul

open X86 X86.Sym X86.Pilot.LayerMulAdd
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

/-- The first operand's low word, its high word broadcast; the second operand and its folded copy. -/
def aLo : VSym := .lanes4 (.reg .r11) (.lit 0) (.lit 0) (.lit 0)
def aBc : VSym := .un (.broadcast 64) .W128 (.lanes4 (.reg .rbx) (.lit 0) (.lit 0) (.lit 0))
def bV : VSym := .lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0)
def b2V : VSym := .bin .xor .W128 bV (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))
/-- Karatsuba's three products and the unreduced coefficients. -/
def p0 : VSym := .bin (.clmul 0) .W128 aLo bV
def p1 : VSym := .bin (.clmul 17) .W128 aBc bV
def p01 : VSym := .bin (.clmul 0) .W128 (.bin .xor .W128 aLo aBc) b2V
def d0 : VSym := .bin .xor .W128 p1 p0
def xp1 : VSym := .bin .or .W128 (.bin .addq .W128 p1 p1) (.un (.shlBytes 8) .W128 (.un (.shrq 63) .W128 p1))
def d1 : VSym := .bin .xor .W128 (.bin .xor .W128 p01 d0) xp1
/-- The reduction. -/
def loV : VSym := .bin (.unpack 64 false) .W128 d0 d1
def hiV : VSym := .bin (.unpack 64 true) .W128 d0 d1
def zV : VSym := .bin .xor .W128 (.bin .addq .W128 hiV hiV) hiV
def RV : VSym := .bin .xor .W128 (.bin .xor .W128 (.bin .xor .W128 loV
  (.bin .shuffleBytes .W128 tV (.un (.shrq 60) .W128 hiV))) (.un (.shlq 3) .W128 zV)) zV
/-- The stored vector. -/
def SV : VSym := .un .low .W128 RV

section
variable [Labels] (E : Env)

theorem rv_red {k : Nat} (hk : k < 2) :
    (RV.eval E).extractLsb' (64 * k) 64 =
      red64 ((loV.eval E).extractLsb' (64 * k) 64) ((hiV.eval E).extractLsb' (64 * k) 64) := by
  rw [RV, xor128 _ _ _ hk, xor128 _ _ _ hk, xor128 _ _ _ hk, shl128 _ _ hk, shuf128 _ _ hk, zV, xor128 _ _ _ hk,
    add128 _ _ hk, red_vec]
  ac_rfl

theorem d0_lane {q : Nat} (hq : q < 2) :
    (d0.eval E).extractLsb' (64 * q) 64 =
      (karD0 (E.regs .r11) (E.regs .rbx) (E.load 1 0 8) (E.load 1 8 8)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d0, p0, p1, aLo, aBc, bV, karD0, VSym.eval, VBin.apply, VUn.apply, Sym.eval,
    BitVec.extractLsb'_xor]
  all_goals lane_simp
  all_goals ac_rfl

theorem d1_lane {q : Nat} (hq : q < 2) :
    (d1.eval E).extractLsb' (64 * q) 64 =
      (karD1 (E.regs .r11) (E.regs .rbx) (E.load 1 0 8) (E.load 1 8 8)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d1, d0, xp1, p0, p1, p01, b2V, aLo, aBc, bV, karD1, karD0, VSym.eval, VBin.apply,
    VUn.apply, Sym.eval, BitVec.extractLsb'_xor]
  all_goals lane_simp
  · rw [lo_shl1]; ac_rfl
  · rw [hi_shl1]; ac_rfl

/-- **The product**: lane `k` of the stored vector is coefficient `k` of `A`'s element times `B`'s. -/
theorem sv_lane {k : Nat} (hk : k < 2) :
    (SV.eval E).extractLsb' (64 * k) 64 = mulE (E.regs .r11) (E.regs .rbx) (E.load 1 0 8) (E.load 1 8 8) k := by
  have hl : (SV.eval E).extractLsb' (64 * k) 64 = (RV.eval E).extractLsb' (64 * k) 64 := by
    simp only [SV, VSym.eval, VUn.apply, lane_vext]
    rw [lane_vlow _ _ _ (w128 hk)]
  rw [hl, rv_red _ hk, loV, hiV, unlo128 _ _ _ hk, unhi128 _ _ _ hk]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have e0 := d0_lane E (q := 0) (by decide)
    have e1 := d0_lane E (q := 1) (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [↓reduceIte, mulE, kar]
    rw [e0, e1]
  · have e0 := d1_lane E (q := 0) (by decide)
    have e1 := d1_lane E (q := 1) (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, mulE, kar]
    rw [e0, e1]

end

end

end X86.Pilot.NC38Mul
