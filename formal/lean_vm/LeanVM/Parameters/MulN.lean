/-
  LeanVM.Parameters.MulN

  The product of `K` on its words in `ℕ`, for the kernel.
-/

module

public import LeanVM.Parameters.Field

/-!
# Products of `K` on words in `ℕ`

The kernel evaluates a product of `K` bit by bit, through `BitVec` and a well-founded fold.
`mulN` is the product on the words of `K` as `ℕ`, in a few dozen operations the kernel evaluates
natively (`ofBits_mulN`): the carry-less product `clmulN` is one product of integers, each factor's
bit `i` moved to bit `8 i` (`spreadN`) so that no column of the product carries into the next, whose
column parities are then gathered back (`packN`); `reduceN` reduces it as `BF64.reduceWords` does.
Moving the bits takes a ladder of shifts and masks, each step halving the blocks (`SpreadInv`,
`PackInv`). The proof reads the integers as polynomials over `ℕ` evaluated at `256`
(`testBit_eval`), whose coefficients map to the carry-less product's over `ZMod 2`. -/

namespace LeanVM.Parameters

open Polynomial CompPoly.RabinCert.Binary

@[expose] public section

/-- `2^64`. -/
def w64 : ℕ := 18446744073709551616

/-- `BF64.tailLow` on a word in `ℕ`. -/
def tailLowN (h : ℕ) : ℕ := h ^^^ (h <<< 1) % w64 ^^^ (h <<< 3) % w64 ^^^ (h <<< 4) % w64

/-- `BF64.tailHigh` on a word in `ℕ`. -/
def tailHighN (h : ℕ) : ℕ := (h >>> 63) ^^^ (h >>> 61) ^^^ (h >>> 60)

/-- `BF64.reduceWords` on words in `ℕ`. -/
def reduceN (hi lo : ℕ) : ℕ := lo ^^^ tailLowN hi ^^^ tailLowN (tailHighN hi)

/-- `c` blocks of `k` bits, the low `h` of each set (`testBit_maskN`). -/
def maskN (k h : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => 2 ^ k * maskN k h c + (2 ^ h - 1)

/-! The ladders' masks, literals the kernel reads at no cost (`maskN` each, `testBit_mask`). -/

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
  spreadStep 7 mask8x1x64 (spreadStep 14 mask16x2x32 (spreadStep 28 mask32x4x16 (spreadStep 56 mask64x8x8
    (spreadStep 112 mask128x16x4 (spreadStep 224 mask256x32x2 x)))))

/-- Bit `8 i` of `x` at bit `i`, `i < 128`: blocks of one bit every `8` doubled seven times. -/
def packN (x : ℕ) : ℕ :=
  packStep 448 mask1024x128x1 (packStep 224 mask512x64x2 (packStep 112 mask256x32x4 (packStep 56 mask128x16x8
    (packStep 28 mask64x8x16 (packStep 14 mask32x4x32 (packStep 7 mask16x2x64 (Nat.land x mask8x1x128)))))))

/-- The carry-less product of the low `64` bits of `a` and `b`: each column of the integer product
of the spread factors counts at most `64` products of bits, below `256`. -/
def clmulN (a b : ℕ) : ℕ := packN (Nat.mul (spreadN (Nat.mod a w64)) (spreadN (Nat.mod b w64)))

/-- The product of `K.ofBits a` and `K.ofBits b`, on words in `ℕ`. -/
def mulN (a b : ℕ) : ℕ := reduceN (Nat.shiftRight (clmulN a b) 64) (Nat.mod (clmulN a b) w64)

/-! ## The masks and the ladders -/

theorem testBit_maskN {k h : ℕ} (hk : h ≤ k) : ∀ c j, (maskN k h c).testBit j = decide (j % k < h ∧ j < c * k)
  | 0, j => by simp [maskN]
  | c + 1, j => by
    have hlt : 2 ^ h - 1 < 2 ^ k :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos h) Nat.one_pos) (Nat.pow_le_pow_right (by omega) hk)
    rw [maskN, Nat.testBit_two_pow_mul_add _ hlt, Nat.succ_mul]
    split_ifs with hj
    · rw [Nat.testBit_two_pow_sub_one, Nat.mod_eq_of_lt hj]
      simp only [decide_eq_decide]
      omega
    · rw [testBit_maskN hk c, Nat.mod_eq_sub_mod (by omega : j ≥ k)]
      simp only [decide_eq_decide]
      omega

/-- A mask given as a literal, by its `maskN`. -/
theorem testBit_mask (m k h c : ℕ) (e : m = maskN k h c) (hk : h ≤ k) :
    ∀ j, m.testBit j = decide (j % k < h ∧ j < c * k) :=
  e ▸ testBit_maskN hk c

theorem testBit_spreadStep (s m x j : ℕ) :
    (spreadStep s m x).testBit j = (m.testBit j && (x.testBit j || (decide (s ≤ j) && x.testBit (j - s)))) := by
  show ((x ||| x <<< s) &&& m).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.and_comm]

theorem testBit_packStep (s m x j : ℕ) :
    (packStep s m x).testBit j = (m.testBit j && (x.testBit j || x.testBit (j + s))) := by
  show ((x ||| x >>> s) &&& m).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_comm, Nat.add_comm s]

/-- `y` holds bit `i` of `x` in blocks of `c` bits every `8 c`, below bit `512`. -/
def SpreadInv (x y c : ℕ) : Prop :=
  ∀ j, y.testBit j = (decide (j % (8 * c) < c ∧ j < 512) && x.testBit (j / (8 * c) * c + j % (8 * c)))

/-- A step of the spreading ladder, from blocks of `c` to blocks of `h`, given where each bit comes from. -/
theorem SpreadInv.step {x y c h s m : ℕ} (hy : SpreadInv x y c)
    (hm : ∀ j, m.testBit j = decide (j % (8 * h) < h ∧ j < 512))
    (ha : ∀ j, j % (8 * h) < h → j < 512 →
      (j % (8 * c) < c ∧ j / (8 * c) * c + j % (8 * c) = j / (8 * h) * h + j % (8 * h) ∧
          (s ≤ j → ¬ (j - s) % (8 * c) < c)) ∨
        (¬ j % (8 * c) < c ∧ s ≤ j ∧ (j - s) % (8 * c) < c ∧ j - s < 512 ∧
          (j - s) / (8 * c) * c + (j - s) % (8 * c) = j / (8 * h) * h + j % (8 * h))) :
    SpreadInv x (spreadStep s m y) h := by
  intro j
  rw [testBit_spreadStep, hm, hy j, hy (j - s)]
  by_cases hj : j % (8 * h) < h ∧ j < 512
  · rcases ha j hj.1 hj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩
    · rw [h2]
      by_cases hs : s ≤ j
      · simp [hj, h1, hs, h3 hs]
      · simp [hj, h1, hs]
    · rw [h5]
      simp [hj, h1, h2, h3, h4]
  · simp [hj]

/-- `y` holds bit `8 i` of `q` in blocks of `c` bits every `8 c`, below bit `1024`. -/
def PackInv (q y c : ℕ) : Prop :=
  ∀ j, y.testBit j = (decide (j % (8 * c) < c ∧ j < 1024) && q.testBit (8 * (j / (8 * c) * c + j % (8 * c))))

/-- A step of the packing ladder, from blocks of `c` to blocks of `d`, given where each bit comes from. -/
theorem PackInv.step {q y c d s m : ℕ} (hy : PackInv q y c)
    (hm : ∀ j, m.testBit j = decide (j % (8 * d) < d ∧ j < 1024))
    (ha : ∀ j, j % (8 * d) < d → j < 1024 →
      (j % (8 * c) < c ∧ j / (8 * c) * c + j % (8 * c) = j / (8 * d) * d + j % (8 * d) ∧
          ¬ (j + s) % (8 * c) < c) ∨
        (¬ j % (8 * c) < c ∧ (j + s) % (8 * c) < c ∧ j + s < 1024 ∧
          (j + s) / (8 * c) * c + (j + s) % (8 * c) = j / (8 * d) * d + j % (8 * d))) :
    PackInv q (packStep s m y) d := by
  intro j
  rw [testBit_packStep, hm, hy j, hy (j + s)]
  by_cases hj : j % (8 * d) < d ∧ j < 1024
  · rcases ha j hj.1 hj.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · rw [h2]
      simp [hj, h1, h3]
    · rw [h4]
      simp [hj, h1, h2, h3]
  · simp [hj]

theorem spreadN_bits {x : ℕ} (hx : x < 2 ^ 64) :
    ∀ j, (spreadN x).testBit j = (decide (j % 8 = 0 ∧ j < 512) && x.testBit (j / 8)) := by
  have h0 : SpreadInv x x 64 := by
    intro j
    by_cases hj : j < 64
    · simp [hj, show j % 512 < 64 ∧ j < 512 by omega, Nat.mod_eq_of_lt (show j < 512 by omega),
        Nat.div_eq_of_lt (show j < 512 by omega)]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp only [Bool.false_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  have s1 := h0.step (h := 32) (s := 224)
    (testBit_mask mask256x32x2 256 32 2 (by decide +kernel) (by omega)) (by omega)
  have s2 := s1.step (h := 16) (s := 112)
    (testBit_mask mask128x16x4 128 16 4 (by decide +kernel) (by omega)) (by omega)
  have s3 := s2.step (h := 8) (s := 56)
    (testBit_mask mask64x8x8 64 8 8 (by decide +kernel) (by omega)) (by omega)
  have s4 := s3.step (h := 4) (s := 28)
    (testBit_mask mask32x4x16 32 4 16 (by decide +kernel) (by omega)) (by omega)
  have s5 := s4.step (h := 2) (s := 14)
    (testBit_mask mask16x2x32 16 2 32 (by decide +kernel) (by omega)) (by omega)
  have s6 := s5.step (h := 1) (s := 7)
    (testBit_mask mask8x1x64 8 1 64 (by decide +kernel) (by omega)) (by omega)
  intro j
  rw [spreadN, s6 j]
  by_cases hj : j % 8 = 0
  · simp [hj]
  · simp [hj]

theorem packN_bits (q : ℕ) : ∀ j, (packN q).testBit j = (decide (j < 128) && q.testBit (8 * j)) := by
  have h0 : PackInv q (Nat.land q mask8x1x128) 1 := by
    intro j
    show (q &&& mask8x1x128).testBit j = _
    rw [Nat.testBit_and, testBit_mask mask8x1x128 8 1 128 (by decide +kernel) (by omega), Bool.and_comm]
    by_cases hj : j % 8 = 0
    · rw [show 8 * (j / (8 * 1) * 1 + j % (8 * 1)) = j by omega]
    · simp [show ¬ j % 8 < 1 by omega]
  have s1 := h0.step (d := 2) (s := 7)
    (testBit_mask mask16x2x64 16 2 64 (by decide +kernel) (by omega)) (by omega)
  have s2 := s1.step (d := 4) (s := 14)
    (testBit_mask mask32x4x32 32 4 32 (by decide +kernel) (by omega)) (by omega)
  have s3 := s2.step (d := 8) (s := 28)
    (testBit_mask mask64x8x16 64 8 16 (by decide +kernel) (by omega)) (by omega)
  have s4 := s3.step (d := 16) (s := 56)
    (testBit_mask mask128x16x8 128 16 8 (by decide +kernel) (by omega)) (by omega)
  have s5 := s4.step (d := 32) (s := 112)
    (testBit_mask mask256x32x4 256 32 4 (by decide +kernel) (by omega)) (by omega)
  have s6 := s5.step (d := 64) (s := 224)
    (testBit_mask mask512x64x2 512 64 2 (by decide +kernel) (by omega)) (by omega)
  have s7 := s6.step (d := 128) (s := 448)
    (testBit_mask mask1024x128x1 1024 128 1 (by decide +kernel) (by omega)) (by omega)
  intro j
  rw [packN, s7 j]
  by_cases hj : j < 128
  · simp [hj, Nat.mod_eq_of_lt (show j < 1024 by omega), Nat.div_eq_of_lt (show j < 1024 by omega),
      show j < 1024 by omega]
  · simp only [hj, decide_false, Bool.false_and, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

/-! ## Integers as polynomials evaluated at `256` -/

/-- The bits `i < 64` of `x`, a polynomial over `ℕ`. -/
noncomputable def bitsPoly (x : ℕ) : ℕ[X] := ∑ i ∈ (Finset.range 64).filter (fun i ↦ x.testBit i = true), X ^ i

theorem coeff_bitsPoly (x q : ℕ) : (bitsPoly x).coeff q = if q < 64 ∧ x.testBit q = true then 1 else 0 := by
  simp [bitsPoly, coeff_X_pow, Finset.sum_ite_eq]

/-- Digit `q` in base `256` of `p` evaluated at `256` is `p`'s coefficient, when every coefficient is a digit. -/
theorem eval_digit : ∀ (q : ℕ) (p : ℕ[X]), (∀ i, p.coeff i < 256) → p.eval 256 / 256 ^ q % 256 = p.coeff q
  | q, p, hp => by
    have he : p.eval 256 = p.coeff 0 + 256 * (divX p).eval 256 := by
      conv_lhs => rw [← divX_mul_X_add p]
      simp only [eval_add, eval_mul, eval_X, eval_C]
      ring
    cases q with
    | zero => rw [pow_zero, Nat.div_one, he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hp 0)]
    | succ q =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, he, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt (hp 0), Nat.zero_add, eval_digit q (divX p) (fun i ↦ by rw [coeff_divX]; exact hp _),
        coeff_divX]

theorem testBit_eval {p : ℕ[X]} (hp : ∀ i, p.coeff i < 256) (q r : ℕ) (hr : r < 8) :
    (p.eval 256).testBit (8 * q + r) = (p.coeff q).testBit r := by
  rw [← eval_digit q p hp, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.mul_comm 8 q, Nat.add_comm r]
  simp [hr]

theorem spreadN_eq {x : ℕ} (hx : x < 2 ^ 64) : spreadN x = (bitsPoly x).eval 256 := by
  have hc : ∀ i, (bitsPoly x).coeff i < 256 := fun i ↦ by rw [coeff_bitsPoly]; split_ifs <;> omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [spreadN_bits hx, ← Nat.div_add_mod j 8, testBit_eval hc _ _ (Nat.mod_lt _ (by omega)), coeff_bitsPoly]
  by_cases hr : j % 8 = 0
  · rw [hr]
    by_cases hq : j / 8 < 64 ∧ x.testBit (j / 8) = true
    · simp [hq, show 8 * (j / 8) < 512 by omega]
    · simp only [hq, ite_false, Nat.zero_testBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h64 : j / 8 < 64
      · exact Or.inr (by simpa [h64] using hq)
      · exact Or.inl (by omega)
  · have h1 : ∀ c : ℕ, c ≤ 1 → c.testBit (j % 8) = false := fun c hc ↦
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : c < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1 _ (by split_ifs <;> omega)]
    simp [hr]


/-! ## The product -/

theorem w64_eq : w64 = 2 ^ 64 := by norm_num [w64]

theorem mod_w64_lt (x : ℕ) : x % w64 < 2 ^ 64 := w64_eq ▸ Nat.mod_lt _ (by norm_num [w64])

theorem coeff_bitsPoly_mul_of_le (a b : ℕ) {k : ℕ} (hk : 127 ≤ k) : (bitsPoly a * bitsPoly b).coeff k = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [coeff_bitsPoly, coeff_bitsPoly]
  split_ifs <;> omega

/-- A column of the product counts at most `127` products of bits. -/
theorem coeff_bitsPoly_mul_lt (a b k : ℕ) : (bitsPoly a * bitsPoly b).coeff k < 256 := by
  by_cases hk : 127 ≤ k
  · rw [coeff_bitsPoly_mul_of_le a b hk]
    omega
  rw [coeff_mul]
  calc ∑ x ∈ Finset.antidiagonal k, (bitsPoly a).coeff x.1 * (bitsPoly b).coeff x.2
      ≤ ∑ _x ∈ Finset.antidiagonal k, 1 * 1 := Finset.sum_le_sum fun x _ ↦ Nat.mul_le_mul
        (by rw [coeff_bitsPoly]; split_ifs <;> omega) (by rw [coeff_bitsPoly]; split_ifs <;> omega)
    _ = k + 1 := by simp
    _ < 256 := by omega

/-- Bit `k` of the carry-less product is the parity of column `k` of the spread product. -/
theorem testBit_clmulN (a b k : ℕ) :
    (clmulN a b).testBit k = decide ((bitsPoly (a % w64) * bitsPoly (b % w64)).coeff k % 2 = 1) := by
  show (packN (spreadN (a % w64) * spreadN (b % w64))).testBit k = _
  rw [packN_bits, spreadN_eq (mod_w64_lt a), spreadN_eq (mod_w64_lt b), ← Polynomial.eval_mul]
  by_cases hk : k < 128
  · have h := testBit_eval (coeff_bitsPoly_mul_lt (a % w64) (b % w64)) k 0 (by omega)
    rw [Nat.add_zero, Nat.testBit_zero] at h
    rw [h]
    simp [hk]
  · simp [hk, coeff_bitsPoly_mul_of_le _ _ (show 127 ≤ k by omega)]

/-- **`clmulN` is the carry-less product.** -/
theorem toPoly_clmulN (a b : ℕ) : toPoly (clmulN a b) = toPoly (a % w64) * toPoly (b % w64) := by
  have hmap : ∀ x < 2 ^ 64, (bitsPoly x).map (Nat.castRingHom (ZMod 2)) = toPoly x := by
    intro x hx
    ext q
    rw [coeff_map, coeff_bitsPoly, coeff_toPoly]
    by_cases hq : q < 64
    · by_cases hbit : x.testBit q <;> simp [hq, hbit]
    · simp [hq, Nat.testBit_lt_two_pow (i := q) (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]
  rw [← hmap _ (mod_w64_lt a), ← hmap _ (mod_w64_lt b), ← Polynomial.map_mul]
  ext k
  rw [coeff_toPoly, testBit_clmulN, coeff_map]
  generalize (bitsPoly (a % w64) * bitsPoly (b % w64)).coeff k = c
  rw [eq_natCast, ← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]

theorem clmulN_lt (a b : ℕ) : clmulN a b < 2 ^ 128 :=
  Nat.lt_pow_two_of_testBit _ fun i hi ↦ by simp [testBit_clmulN, coeff_bitsPoly_mul_of_le _ _ (show 127 ≤ i by omega)]

/-- A vector of bits as a polynomial is the bit mask's. -/
theorem toPoly_ofNat (w n : ℕ) : BinaryField.toPoly (BitVec.ofNat w n) = toPoly (n % 2 ^ w) := by
  ext k
  rw [BinaryField.toPoly_coeff, coeff_toPoly, Nat.testBit_mod_two_pow]
  by_cases hk : k < w
  · rw [dite_eq_left hk, show (BitVec.ofNat w n).getLsb ⟨k, hk⟩ = (BitVec.ofNat w n).getLsbD k from rfl,
      BitVec.getLsbD_ofNat]
  · rw [dite_eq_right hk]
    simp [hk]

theorem reduceWords_toNat (hi lo : UInt64) :
    (BF64.reduceWords hi lo).toNat = reduceN hi.toNat lo.toNat := by
  simp [BF64.reduceWords, BF64.tailLow, BF64.tailHigh, reduceN, tailLowN, tailHighN, w64]

/-- **`mulN` is the product of `K`.** -/
theorem ofBits_mulN (a b : ℕ) : K.ofBits (mulN a b) = K.ofBits a * K.ofBits b := by
  have hr := clmulN_lt a b
  generalize hr' : clmulN a b = r at hr
  have hcl : BinaryField.carryLessMul (w := 128) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 128 r := by
    apply BF64.bitVec_toPoly_injective
    rw [BinaryField.toPoly_carryLessMul _ _ (by norm_num), toPoly_ofNat, toPoly_ofNat, toPoly_ofNat,
      Nat.mod_eq_of_lt hr, ← hr', toPoly_clmulN, w64_eq]
  have hw : BF64.wordsToBitVec (UInt64.ofNat (r >>> 64), UInt64.ofNat r) = BitVec.ofNat 128 r := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BF64.wordsToBitVec]
    rw [BitVec.getLsbD_append, UInt64.toBitVec_ofNat', UInt64.toBitVec_ofNat', BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight]
    split_ifs with h
    · simp [h, hi]
    · rw [show 64 + (i - 64) = i by omega]
      simp [hi, show i - 64 < 64 by omega]
  have hhi : (UInt64.ofNat (r >>> 64)).toNat = r >>> 64 := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt]
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hr)
  have hlo : (UInt64.ofNat r).toNat = r % w64 := by rw [UInt64.toNat_ofNat', w64_eq]
  show BF64.ofBitVec (BitVec.ofNat 64 (reduceN (clmulN a b >>> 64) (clmulN a b % w64))) =
    BF64.mul (BF64.ofBitVec (BitVec.ofNat 64 a)) (BF64.ofBitVec (BitVec.ofNat 64 b))
  rw [hr', BF64.mul]
  congr 1
  show _ = BF64.reduce (BinaryField.carryLessMul (w := 128) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b))
  rw [hcl, ← hw, ← BF64.reduceWords_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, UInt64.toNat_toBitVec, reduceWords_toNat, hhi, hlo]
  exact Nat.mod_eq_of_lt (by rw [← hhi, ← hlo, ← reduceWords_toNat]; exact UInt64.toNat_lt _)

/-- **A product of `K` on its words**: the form a kernel decision multiplies by native operations on
`ℕ`, rather than bit by bit through `BitVec`. -/
theorem K.mul_eq_ofBits_mulN (a b : K) :
    a * b = K.ofBits (mulN a.toBitVec.toNat b.toBitVec.toNat) := by
  rw [ofBits_mulN, K.ofBits_toNat, K.ofBits_toNat]

end

end LeanVM.Parameters
