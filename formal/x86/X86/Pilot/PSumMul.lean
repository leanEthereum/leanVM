module

public import X86.Pilot.LayerMulAdd

/-!
# `sumcheck::product_sumcheck`: an element's two inlined products

`LayerMulAdd`'s template (`RV'`) over factors `A`, `B` and `A2 = A + (A.hi, 0)`, `B2 = B + (B.hi, 0)` (whose low words
the binary takes from scalar sums). The element turn's `zero` product `a0 * b0` (`RZ`: `a[i]`, `b[i]` in regions 1, 2)
and `infinity` product `(a0 + a1)(b0 + b1)` (`RI`: with `a[i + width]`, `b[i + width]` in regions 3, 4); each lane is
`LayerMulAdd.mulE` of the factors (`rvZ_lane`, `rvI_lane`).
-/

namespace X86.Pilot.PSumMul

open X86.Sym
open X86.Pilot.LayerMulAdd (tV mulE xor128 shl128 add128 shuf128 unlo128 unhi128)
open X86.Pilot.ReduceMap (red64)
open X86.Pilot.VecLanes
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

/-- The template's products, Karatsuba terms and reduction. -/
def P0 (A B : VSym) : VSym := .bin (.clmul 0) .W128 A B
def P1 (A B : VSym) : VSym := .bin (.clmul 17) .W128 A B
def P01 (A2 B2 : VSym) : VSym := .bin (.clmul 0) .W128 A2 B2
def D0 (A B : VSym) : VSym := .bin .xor .W128 (P1 A B) (P0 A B)
def XP1 (A B : VSym) : VSym :=
  .bin .or .W128 (.bin .addq .W128 (P1 A B) (P1 A B)) (.un (.shlBytes 8) .W128 (.un (.shrq 63) .W128 (P1 A B)))
def D1 (A B A2 B2 : VSym) : VSym := .bin .xor .W128 (.bin .xor .W128 (P01 A2 B2) (D0 A B)) (XP1 A B)
def LoV (A B A2 B2 : VSym) : VSym := .bin (.unpack 64 false) .W128 (D0 A B) (D1 A B A2 B2)
def HiV (A B A2 B2 : VSym) : VSym := .bin (.unpack 64 true) .W128 (D0 A B) (D1 A B A2 B2)
def ZV (A B A2 B2 : VSym) : VSym := .bin .xor .W128 (.bin .addq .W128 (HiV A B A2 B2) (HiV A B A2 B2)) (HiV A B A2 B2)
/-- **The reduced product** of `A` and `B`. -/
def RV' (A B A2 B2 : VSym) : VSym := .bin .xor .W128 (.bin .xor .W128 (.bin .xor .W128 (LoV A B A2 B2)
  (.bin .shuffleBytes .W128 tV (.un (.shrq 60) .W128 (HiV A B A2 B2)))) (.un (.shlq 3) .W128 (ZV A B A2 B2)))
  (ZV A B A2 B2)

/-- An element's words in region `r`, a word in the low lane. -/
def l2 (r : Nat) : VSym := .lanes4 (.load r 0 8) (.load r 8 8) (.lit 0) (.lit 0)
def l1 (x : Sym) : VSym := .lanes4 x (.lit 0) (.lit 0) (.lit 0)

def aZ : VSym := l2 1
def bZ : VSym := l2 2
def aZ2 : VSym := .bin .xor .W128 aZ (l1 (.load 1 8 8))
def bZ2 : VSym := .bin .xor .W128 bZ (l1 (.load 2 8 8))
def aI : VSym := .bin .xor .W128 aZ (l2 3)
def bI : VSym := .bin .xor .W128 bZ (l2 4)
def aI2 : VSym := .bin .xor .W128 aI (l1 (.bin .xor .W64 (.load 1 8 8) (.load 3 8 8)))
def bI2 : VSym := .bin .xor .W128 bI (l1 (.bin .xor .W64 (.load 2 8 8) (.load 4 8 8)))

/-- `a[i] * b[i]`. -/
def RZ : VSym := RV' aZ bZ aZ2 bZ2
/-- `(a[i] + a[i + width]) * (b[i] + b[i + width])`. -/
def RI : VSym := RV' aI bI aI2 bI2

section
variable [Labels] (E : Env)

theorem rv_red (A B A2 B2 : VSym) {k : Nat} (hk : k < 2) :
    ((RV' A B A2 B2).eval E).extractLsb' (64 * k) 64 =
      red64 (((LoV A B A2 B2).eval E).extractLsb' (64 * k) 64) (((HiV A B A2 B2).eval E).extractLsb' (64 * k) 64) := by
  rw [RV', xor128 _ _ _ hk, xor128 _ _ _ hk, xor128 _ _ _ hk, shl128 _ _ hk, shuf128 _ _ hk, ZV, xor128 _ _ _ hk,
    add128 _ _ hk, red_vec]
  ac_rfl

/-- From the Karatsuba terms' lanes, the product's. -/
theorem rv_lane' {A B A2 B2 : VSym} {a0 a1 b0 b1 : BitVec 64}
    (h0 : ∀ q < 2, ((D0 A B).eval E).extractLsb' (64 * q) 64 = (karD0 a0 a1 b0 b1).extractLsb' (64 * q) 64)
    (h1 : ∀ q < 2, ((D1 A B A2 B2).eval E).extractLsb' (64 * q) 64 = (karD1 a0 a1 b0 b1).extractLsb' (64 * q) 64)
    {k : Nat} (hk : k < 2) : ((RV' A B A2 B2).eval E).extractLsb' (64 * k) 64 = mulE a0 a1 b0 b1 k := by
  rw [rv_red _ _ _ _ _ hk, LoV, HiV, unlo128 _ _ _ hk, unhi128 _ _ _ hk]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · have e0 := h0 0 (by decide)
    have e1 := h0 1 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [↓reduceIte, mulE, kar]
    rw [e0, e1]
  · have e0 := h1 0 (by decide)
    have e1 := h1 1 (by decide)
    simp only [Nat.mul_zero, Nat.mul_one] at e0 e1
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, mulE, kar]
    rw [e0, e1]

/-- Region `r`'s word at `o`. -/
abbrev L (r o : Nat) : BitVec 64 := E.load r o 8

theorem rvZ_lane {k : Nat} (hk : k < 2) :
    (RZ.eval E).extractLsb' (64 * k) 64 = mulE (L E 1 0) (L E 1 8) (L E 2 0) (L E 2 8) k := by
  refine rv_lane' E (fun q hq => ?_) (fun q hq => ?_) hk
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals simp only [D0, P0, P1, aZ, bZ, l2, karD0, VSym.eval, VBin.apply, Sym.eval, BitVec.extractLsb'_xor]
    all_goals lane_simp
    all_goals ac_rfl
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals simp only [D1, D0, XP1, P0, P1, P01, aZ, bZ, aZ2, bZ2, l2, l1, karD1, karD0, VSym.eval, VBin.apply,
      VUn.apply, Sym.eval, BitVec.extractLsb'_xor]
    all_goals lane_simp
    · rw [lo_shl1]; ac_rfl
    · rw [hi_shl1]; ac_rfl

theorem rvI_lane {k : Nat} (hk : k < 2) :
    (RI.eval E).extractLsb' (64 * k) 64 =
      mulE (L E 1 0 ^^^ L E 3 0) (L E 1 8 ^^^ L E 3 8) (L E 2 0 ^^^ L E 4 0) (L E 2 8 ^^^ L E 4 8) k := by
  refine rv_lane' E (fun q hq => ?_) (fun q hq => ?_) hk
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals simp only [D0, P0, P1, aI, bI, aZ, bZ, l2, karD0, VSym.eval, VBin.apply, Sym.eval,
      BitVec.extractLsb'_xor]
    all_goals lane_simp
    all_goals ac_rfl
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    all_goals simp only [D1, D0, XP1, P0, P1, P01, aI, bI, aI2, bI2, aZ, bZ, l2, l1, karD1, karD0, VSym.eval,
      VBin.apply, VUn.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.extractLsb'_xor]
    all_goals lane_simp
    · rw [lo_shl1]; ac_rfl
    · rw [hi_shl1]; ac_rfl

end

end

end X86.Pilot.PSumMul
