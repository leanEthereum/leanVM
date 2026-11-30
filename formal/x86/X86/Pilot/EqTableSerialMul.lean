module

public import X86.Pilot.LayerMulAdd

/-!
# `multilinear::eq_table_serial`'s inline `F128` product

Each inner turn of `eq_table_serial` multiplies `l = eq[j]` (16 bytes at region 1) by `r_i` (its words in XMM1,
variables 0 and 1, unpacked; `r0 + r1` below `r1` in XMM2) inline: Karatsuba over `VPCLMULQDQ` with the element as the
first operand, then `gf2_64::reduce` through the `VPSHUFB` table (`LayerMulAdd.tV`). Lane `k` of the result is
`LayerMulAdd.mulE`'s coefficient `k` of `l * r_i`.
-/

namespace X86.Pilot.EqTableSerial

open X86 X86.Sym
open X86.Pilot.LayerMulAdd (mulE tV xor128 shl128 add128 shuf128 unlo128 unhi128)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

/-- `r_i` in XMM1 as the binary builds it (its words, variables 0 and 1, unpacked), `r0 + r1` below `r1` in XMM2. -/
def aV : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.var 0) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.var 1) (.lit 0) (.lit 0) (.lit 0))
def a2V : VSym := .bin .xor .W128 aV (.lanes4 (.var 1) (.lit 0) (.lit 0) (.lit 0))
/-- The element `l` (region 1) and its folded copy. -/
def lV : VSym := .lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0)
def l2V : VSym := .bin .xor .W128 lV (.lanes4 (.load 1 8 8) (.lit 0) (.lit 0) (.lit 0))
/-- Karatsuba's three products, the element first, and the unreduced coefficients. -/
def p0 : VSym := .bin (.clmul 0) .W128 lV aV
def p1 : VSym := .bin (.clmul 17) .W128 lV aV
def p01 : VSym := .bin (.clmul 0) .W128 l2V a2V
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
      (karD0 (E.load 1 0 8) (E.load 1 8 8) (E.vars 0) (E.vars 1)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d0, p0, p1, aV, lV, karD0, VSym.eval, VBin.apply, Sym.eval, BitVec.extractLsb'_xor]
  all_goals lane_simp
  all_goals ac_rfl

theorem d1_lane {q : Nat} (hq : q < 2) :
    (d1.eval E).extractLsb' (64 * q) 64 =
      (karD1 (E.load 1 0 8) (E.load 1 8 8) (E.vars 0) (E.vars 1)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d1, d0, xp1, p0, p1, p01, a2V, l2V, aV, lV, karD1, karD0, VSym.eval, VBin.apply, VUn.apply,
    Sym.eval, BitVec.extractLsb'_xor]
  all_goals lane_simp
  · rw [lo_shl1]; ac_rfl
  · rw [hi_shl1]; ac_rfl

/-- **The product**: lane `k` of the reduced vector is coefficient `k` of `l * r`. -/
theorem rv_lane {k : Nat} (hk : k < 2) :
    (RV.eval E).extractLsb' (64 * k) 64 = mulE (E.load 1 0 8) (E.load 1 8 8) (E.vars 0) (E.vars 1) k := by
  rw [rv_red _ hk, loV, hiV, unlo128 _ _ _ hk, unhi128 _ _ _ hk]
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

/-- The stored vector's lanes are the reduced vector's. -/
theorem sv_lane {k : Nat} (hk : k < 2) :
    (SV.eval E).extractLsb' (64 * k) 64 = mulE (E.load 1 0 8) (E.load 1 8 8) (E.vars 0) (E.vars 1) k := by
  have hl : (SV.eval E).extractLsb' (64 * k) 64 = (RV.eval E).extractLsb' (64 * k) 64 := by
    simp only [SV, VSym.eval, VUn.apply, lane_vext]
    rw [lane_vlow _ _ _ (X86.Pilot.LayerMulAdd.w128 hk)]
  rw [hl, rv_lane _ hk]

end

end

end X86.Pilot.EqTableSerial
