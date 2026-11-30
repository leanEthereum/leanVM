module

public import X86.Pilot.LayerMulAdd

/-!
# `multilinear::fold`: the inner loop's product

A turn of the inner loop computes `t * (lo + hi)` for the challenge `t` (variables 0 and 1, `cV`) and the elements
`lo` (region 1) and `hi` (region 2): `LayerMulAdd`'s template with `b` the sum `xV` and `b + (b1, 0)` the vector
`x2V`, whose high word the binary takes from the scalar sum. Each lane of `RV` is `LayerMulAdd.mulE` of the challenge
and the sum.
-/

namespace X86.Pilot.MlFold

open X86.Sym
open X86.Pilot.LayerMulAdd (tV mulE xor128 shl128 add128 shuf128 unlo128 unhi128)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

/-- The challenge `(t0, t1)` (variables 0 and 1) in XMM5, as the binary builds it: an unpack of two `VMOVQ`s. -/
def cV : VSym := .bin (.unpack 64 false) .W128 (.lanes4 (.var 0) (.lit 0) (.lit 0) (.lit 0))
  (.lanes4 (.var 1) (.lit 0) (.lit 0) (.lit 0))
/-- `(t0 + t1, t1)` in XMM6. -/
def c2V : VSym := .bin .xor .W128 cV (.lanes4 (.var 1) (.lit 0) (.lit 0) (.lit 0))
/-- `hi + lo`, the elements' words in regions 2 and 1. -/
def xV : VSym := .bin .xor .W128 (.lanes4 (.load 2 0 8) (.load 2 8 8) (.lit 0) (.lit 0))
  (.lanes4 (.load 1 0 8) (.load 1 8 8) (.lit 0) (.lit 0))
/-- `xV + (x1, 0)`, `x1` the scalar sum of the high words. -/
def x2V : VSym := .bin .xor .W128 xV (.lanes4 (.bin .xor .W64 (.load 2 8 8) (.load 1 8 8)) (.lit 0) (.lit 0) (.lit 0))
def p0 : VSym := .bin (.clmul 0) .W128 cV xV
def p1 : VSym := .bin (.clmul 17) .W128 cV xV
def p01 : VSym := .bin (.clmul 0) .W128 c2V x2V
def d0 : VSym := .bin .xor .W128 p1 p0
def xp1 : VSym := .bin .or .W128 (.bin .addq .W128 p1 p1) (.un (.shlBytes 8) .W128 (.un (.shrq 63) .W128 p1))
def d1 : VSym := .bin .xor .W128 (.bin .xor .W128 p01 d0) xp1
def loV : VSym := .bin (.unpack 64 false) .W128 d0 d1
def hiV : VSym := .bin (.unpack 64 true) .W128 d0 d1
def zV : VSym := .bin .xor .W128 (.bin .addq .W128 hiV hiV) hiV
/-- The reduced product `t * (lo + hi)`. -/
def RV : VSym := .bin .xor .W128 (.bin .xor .W128 (.bin .xor .W128 loV
  (.bin .shuffleBytes .W128 tV (.un (.shrq 60) .W128 hiV))) (.un (.shlq 3) .W128 zV)) zV

section
variable [Labels] (E : Env)

/-- Word `h` of the sum `lo + hi`. -/
def xW (h : Nat) : BitVec 64 := E.load 2 (8 * h) 8 ^^^ E.load 1 (8 * h) 8

theorem rv_red {k : Nat} (hk : k < 2) :
    (RV.eval E).extractLsb' (64 * k) 64 =
      red64 ((loV.eval E).extractLsb' (64 * k) 64) ((hiV.eval E).extractLsb' (64 * k) 64) := by
  rw [RV, xor128 _ _ _ hk, xor128 _ _ _ hk, xor128 _ _ _ hk, shl128 _ _ hk, shuf128 _ _ hk, zV, xor128 _ _ _ hk,
    add128 _ _ hk, red_vec]
  ac_rfl

theorem d0_lane {q : Nat} (hq : q < 2) :
    (d0.eval E).extractLsb' (64 * q) 64 = (karD0 (E.vars 0) (E.vars 1) (xW E 0) (xW E 1)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d0, p0, p1, cV, xV, xW, karD0, VSym.eval, VBin.apply, Sym.eval, BitVec.extractLsb'_xor]
  all_goals lane_simp
  all_goals ac_rfl

theorem d1_lane {q : Nat} (hq : q < 2) :
    (d1.eval E).extractLsb' (64 * q) 64 = (karD1 (E.vars 0) (E.vars 1) (xW E 0) (xW E 1)).extractLsb' (64 * q) 64 := by
  obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
  all_goals simp only [d1, d0, xp1, p0, p1, p01, c2V, x2V, cV, xV, xW, karD1, karD0, VSym.eval, VBin.apply,
    VUn.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.extractLsb'_xor]
  all_goals lane_simp
  · rw [lo_shl1]; ac_rfl
  · rw [hi_shl1]; ac_rfl

/-- **The product's lanes**: lane `k` of `RV` is coefficient `k` of `t * (lo + hi)`. -/
theorem rv_lane {k : Nat} (hk : k < 2) :
    (RV.eval E).extractLsb' (64 * k) 64 = mulE (E.vars 0) (E.vars 1) (xW E 0) (xW E 1) k := by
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

end

end

end X86.Pilot.MlFold
