/-
  Common.Generator.MulNBits (a copy of lean_vm's `LeanVM.Parameters.MulNBits`)

  The product of `K` on its words in `ℕ`: its definitions, and the ladders that spread and pack
  the bits.
-/

module

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Nat.Even

/-!
# `mulN` and its bit ladders

The definitions of `mulN` (`LeanVM.Parameters.MulN` proves it the product of `K`), and the bits of
`spreadN` and `packN` (`spreadN_bits`, `packN_bits`), each a ladder of shifts and masks halving the
blocks (`SpreadInv`, `PackInv`). -/

namespace LeanVM.Parameters

@[expose] public section

/-- `2^64`. -/
def w64 : ℕ := 18446744073709551616

/-- `K.tailLow` on a word in `ℕ`. -/
def tailLowN (h : ℕ) : ℕ := h ^^^ (h <<< 1) % w64 ^^^ (h <<< 3) % w64 ^^^ (h <<< 4) % w64

/-- `K.tailHigh` on a word in `ℕ`. -/
def tailHighN (h : ℕ) : ℕ := (h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60)

/-- `K.reduce` on words in `ℕ`. -/
def reduceN (hi lo : ℕ) : ℕ := lo ^^^ tailLowN hi ^^^ tailLowN (tailHighN hi)

/-- `c` blocks of `k` bits, the low `h` of each set (`testBit_maskN`). -/
def maskN (k h : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => 2 ^ k * maskN k h c + (2 ^ h - 1)

/-! The ladders' masks, literals the kernel reads at no cost (each a `maskN`). -/

/-- `maskN 8 1 128`. -/
def mask8x1x128 : ℕ := 0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101

/-- `maskN 256 32 2`. -/
def mask256x32x2 : ℕ := 0xffffffff00000000000000000000000000000000000000000000000000000000ffffffff

/-- `maskN 128 16 4`. -/
def mask128x16x4 : ℕ := 0xffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff

/-- `maskN 64 8 8`. -/
def mask64x8x8 : ℕ := 0xff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff

/-- `maskN 32 4 16`. -/
def mask32x4x16 : ℕ := 0xf0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f

/-- `maskN 16 2 32`. -/
def mask16x2x32 : ℕ := 0x30003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003

/-- `maskN 8 1 64`. -/
def mask8x1x64 : ℕ := 0x1010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101

/-- `maskN 16 2 64`. -/
def mask16x2x64 : ℕ := 0x3000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003000300030003

/-- `maskN 32 4 32`. -/
def mask32x4x32 : ℕ := 0xf0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f0000000f

/-- `maskN 64 8 16`. -/
def mask64x8x16 : ℕ := 0xff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff00000000000000ff

/-- `maskN 128 16 8`. -/
def mask128x16x8 : ℕ := 0xffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff0000000000000000000000000000ffff

/-- `maskN 256 32 4`. -/
def mask256x32x4 : ℕ := 0xffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000ffffffff

/-- `maskN 512 64 2`. -/
def mask512x64x2 : ℕ := 0xffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff

/-- `maskN 1024 128 1`. -/
def mask1024x128x1 : ℕ := 0xffffffffffffffffffffffffffffffff

/-- `x` and `x` shifted left by `s`, masked by `m`. -/
def spreadStep (s m x : ℕ) : ℕ := Nat.land (Nat.lor x (Nat.shiftLeft x s)) m

/-- `x` and `x` shifted right by `s`, masked by `m`. -/
def packStep (s m x : ℕ) : ℕ := Nat.land (Nat.lor x (Nat.shiftRight x s)) m

/-- Bit `i < 64` of `x` at bit `8 i`: blocks of `64` bits every `512` halved six times. -/
def spreadN (x : ℕ) : ℕ :=
  spreadStep 7 mask8x1x64 (spreadStep 14 mask16x2x32 (spreadStep 28 mask32x4x16
    (spreadStep 56 mask64x8x8 (spreadStep 112 mask128x16x4 (spreadStep 224 mask256x32x2 x)))))

/-- Bit `8 i` of `x` at bit `i`, `i < 128`: blocks of one bit every `8` doubled seven times. -/
def packN (x : ℕ) : ℕ :=
  packStep 448 mask1024x128x1 (packStep 224 mask512x64x2 (packStep 112 mask256x32x4
    (packStep 56 mask128x16x8 (packStep 28 mask64x8x16 (packStep 14 mask32x4x32
      (packStep 7 mask16x2x64 (Nat.land x mask8x1x128)))))))

/-- The carry-less product of the low `64` bits of `a` and `b`: each column of the integer product
of the spread factors counts at most `64` products of bits, below `256`. -/
def clmulN (a b : ℕ) : ℕ := packN (Nat.mul (spreadN (Nat.mod a w64)) (spreadN (Nat.mod b w64)))

/-- The product of `K.ofBits a` and `K.ofBits b`, on words in `ℕ`. -/
def mulN (a b : ℕ) : ℕ := reduceN (Nat.shiftRight (clmulN a b) 64) (Nat.mod (clmulN a b) w64)

/-! ## The masks and the ladders

Bit `r` of block `q` of `k`-bit blocks is bit `k q + r`, `r < k`: the masks and each rung of the
ladders are stated so, by blocks, whatever their size. -/

theorem testBit_maskN {k h : ℕ} (hk : h ≤ k) :
    ∀ c q r, r < k → (maskN k h c).testBit (k * q + r) = decide (r < h ∧ q < c)
  | 0, q, r, _ => by simp [maskN]
  | c + 1, q, r, hr => by
    have hlt : 2 ^ h - 1 < 2 ^ k :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos h) Nat.one_pos)
        (Nat.pow_le_pow_right (by omega) hk)
    rw [maskN, Nat.testBit_two_pow_mul_add _ hlt]
    rcases q with _ | q
    · simp only [Nat.mul_zero, Nat.zero_add, ite_eq_left hr]
      simp
    · rw [Nat.mul_succ]
      split_ifs with hq
      · omega
      · rw [show k * q + k + r - k = k * q + r by omega, testBit_maskN hk c q r hr]
        simp

theorem testBit_spreadStep (s m x j : ℕ) :
    (spreadStep s m x).testBit j =
      (m.testBit j && (x.testBit j || (decide (s ≤ j) && x.testBit (j - s)))) := by
  show ((x ||| x <<< s) &&& m).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.and_comm]

theorem testBit_packStep (s m x j : ℕ) :
    (packStep s m x).testBit j = (m.testBit j && (x.testBit j || x.testBit (j + s))) := by
  show ((x ||| x >>> s) &&& m).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_comm, Nat.add_comm s]

/-- `y` holds bit `i` of `x` in blocks of `c` bits every `8 c`, the first `n`. -/
def SpreadInv (x y c n : ℕ) : Prop :=
  ∀ q r, r < 8 * c → y.testBit (8 * c * q + r) = (decide (r < c ∧ q < n) && x.testBit (c * q + r))

/-- A rung of the spreading ladder: each block of `2 h` bits halved, its high half moved up by
`7 h`. -/
theorem SpreadInv.step {x y h n s m : ℕ} (hy : SpreadInv x y (2 * h) n) (hh : 0 < h)
    (hs : s = 7 * h) (e : m = maskN (8 * h) h (2 * n)) :
    SpreadInv x (spreadStep s m y) h (2 * n) := by
  subst hs
  intro q r hr
  rw [testBit_spreadStep, e, testBit_maskN (by omega) _ _ _ hr]
  by_cases hrh : r < h
  swap
  · simp [hrh]
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' q
  · have e1 : 8 * h * (2 * p) + r = 8 * (2 * h) * p + r := by ring
    have hs : (decide (7 * h ≤ 8 * (2 * h) * p + r) &&
        y.testBit (8 * (2 * h) * p + r - 7 * h)) = false := by
      rcases p with _ | p
      · simp only [Nat.mul_zero, Nat.zero_add, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      · have e2 : 8 * (2 * h) * (p + 1) = 8 * (2 * h) * p + 16 * h := by ring
        rw [e2, show 8 * (2 * h) * p + 16 * h + r - 7 * h = 8 * (2 * h) * p + (9 * h + r) by omega,
          hy p _ (by omega)]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
    rw [e1, hy p r (by omega), hs, Bool.or_false, show 2 * h * p + r = h * (2 * p) + r by ring]
    by_cases hp : p < n <;>
      simp [hrh, hp, show r < 2 * h by omega, show (2 * p < 2 * n ↔ p < n) by omega]
  · have e1 : 8 * h * (2 * p + 1) + r = 8 * (2 * h) * p + (8 * h + r) := by ring
    rw [e1, hy p _ (by omega),
      show 8 * (2 * h) * p + (8 * h + r) - 7 * h = 8 * (2 * h) * p + (h + r) by omega,
      hy p _ (by omega), show 2 * h * p + (h + r) = h * (2 * p + 1) + r by ring]
    by_cases hp : p < n <;>
      simp [hrh, hp, show ¬ 8 * h + r < 2 * h by omega, show h + r < 2 * h by omega,
        show 7 * h ≤ 8 * (2 * h) * p + (8 * h + r) by omega,
        show (2 * p + 1 < 2 * n ↔ p < n) by omega]

/-- `y` holds bit `8 i` of `z` in blocks of `c` bits every `8 c`, the first `n`. -/
def PackInv (z y c n : ℕ) : Prop :=
  ∀ q r, r < 8 * c →
    y.testBit (8 * c * q + r) = (decide (r < c ∧ q < n) && z.testBit (8 * (c * q + r)))

/-- A rung of the packing ladder: each two blocks of `c` bits joined, the high one moved down by
`7 c`. -/
theorem PackInv.step {z y c n s m : ℕ} (hy : PackInv z y c (2 * n)) (hc : 0 < c) (hs : s = 7 * c)
    (e : m = maskN (8 * (2 * c)) (2 * c) n) : PackInv z (packStep s m y) (2 * c) n := by
  subst hs
  intro q r hr
  rw [testBit_packStep, e, testBit_maskN (by omega) _ _ _ hr]
  by_cases hrc : r < 2 * c
  swap
  · simp [hrc]
  have e1 : 8 * (2 * c) * q + r = 8 * c * (2 * q) + r := by ring
  by_cases hlo : r < c
  · rw [e1, hy _ r (by omega),
      show 8 * c * (2 * q) + r + 7 * c = 8 * c * (2 * q) + (7 * c + r) by omega,
      hy _ _ (by omega), show c * (2 * q) + r = 2 * c * q + r by ring]
    by_cases hq : q < n <;>
      simp [hlo, hq, hrc, show ¬ 7 * c + r < c by omega, show (2 * q < 2 * n ↔ q < n) by omega]
  · rw [e1, hy _ r (by omega), show 8 * c * (2 * q) + r + 7 * c = 8 * c * (2 * q + 1) + (r - c) by
      rw [show 8 * c * (2 * q + 1) = 8 * c * (2 * q) + 8 * c by ring]; omega, hy _ _ (by omega),
      show c * (2 * q + 1) + (r - c) = 2 * c * q + r by
        rw [show c * (2 * q + 1) = 2 * c * q + c by ring]; omega]
    by_cases hq : q < n <;>
      simp [hlo, hq, hrc, show r - c < c by omega, show (2 * q + 1 < 2 * n ↔ q < n) by omega]

theorem spreadN_bits {x : ℕ} (hx : x < 2 ^ 64) :
    ∀ j, (spreadN x).testBit j = (decide (j % 8 = 0 ∧ j < 512) && x.testBit (j / 8)) := by
  have h0 : SpreadInv x x 64 1 := by
    intro q r hr
    rcases q with _ | q
    · by_cases h64 : r < 64
      · simp [h64]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
        simp [h64]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  have s1 := h0.step (h := 32) (s := 224) (m := mask256x32x2) (by omega) rfl (by decide +kernel)
  have s2 := s1.step (h := 16) (s := 112) (m := mask128x16x4) (by omega) rfl (by decide +kernel)
  have s3 := s2.step (h := 8) (s := 56) (m := mask64x8x8) (by omega) rfl (by decide +kernel)
  have s4 := s3.step (h := 4) (s := 28) (m := mask32x4x16) (by omega) rfl (by decide +kernel)
  have s5 := s4.step (h := 2) (s := 14) (m := mask16x2x32) (by omega) rfl (by decide +kernel)
  have s := s5.step (h := 1) (s := 7) (m := mask8x1x64) (by omega) rfl (by decide +kernel)
  intro j
  have hj := s (j / 8) (j % 8) (Nat.mod_lt _ (by omega))
  rw [show 8 * 1 * (j / 8) + j % 8 = j by omega] at hj
  rw [spreadN, hj]
  by_cases h8 : j % 8 = 0
  · simp [h8, show (j < 512 ↔ j / 8 < 64) by omega]
  · simp [h8]

theorem packN_bits (z : ℕ) :
    ∀ j, (packN z).testBit j = (decide (j < 128) && z.testBit (8 * j)) := by
  have h0 : PackInv z (Nat.land z mask8x1x128) 1 128 := by
    intro q r hr
    show (z &&& mask8x1x128).testBit _ = _
    rw [Nat.testBit_and, show mask8x1x128 = maskN 8 1 128 by decide +kernel,
      testBit_maskN (by omega) _ _ _ hr, Bool.and_comm]
    by_cases h0 : r < 1
    · obtain rfl : r = 0 := by omega
      simp
    · simp [h0]
  have s1 := h0.step (c := 1) (n := 64) (s := 7) (m := mask16x2x64)
    (by omega) rfl (by decide +kernel)
  have s2 := s1.step (c := 2) (n := 32) (s := 14) (m := mask32x4x32)
    (by omega) rfl (by decide +kernel)
  have s3 := s2.step (c := 4) (n := 16) (s := 28) (m := mask64x8x16)
    (by omega) rfl (by decide +kernel)
  have s4 := s3.step (c := 8) (n := 8) (s := 56) (m := mask128x16x8)
    (by omega) rfl (by decide +kernel)
  have s5 := s4.step (c := 16) (n := 4) (s := 112) (m := mask256x32x4)
    (by omega) rfl (by decide +kernel)
  have s6 := s5.step (c := 32) (n := 2) (s := 224) (m := mask512x64x2)
    (by omega) rfl (by decide +kernel)
  have s := s6.step (c := 64) (n := 1) (s := 448) (m := mask1024x128x1)
    (by omega) rfl (by decide +kernel)
  intro j
  have hj := s (j / 1024) (j % 1024) (Nat.mod_lt _ (by omega))
  rw [show 8 * (2 * 64) * (j / 1024) + j % 1024 = j by omega] at hj
  rw [packN, hj]
  by_cases h : j < 128
  · simp [h, Nat.div_eq_of_lt (show j < 1024 by omega), Nat.mod_eq_of_lt (show j < 1024 by omega)]
  · simp only [h, decide_false, Bool.false_and, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

theorem w64_eq : w64 = 2 ^ 64 := by norm_num [w64]

theorem mod_w64_lt (x : ℕ) : x % w64 < 2 ^ 64 := w64_eq ▸ Nat.mod_lt _ (by norm_num [w64])

end

end LeanVM.Parameters
