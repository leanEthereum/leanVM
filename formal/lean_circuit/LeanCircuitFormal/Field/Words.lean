module

public import LeanCircuit.Field
public import FastFields.FieldWords
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Reverse
import Init.Internal.Order.While

/-!
# The generator's product on words is the product of `K`

`LeanCircuit.mulKWord` multiplies two words as `verifier::K` does: `clmulLow` is the low word of
the carry-less product, computed by integer products of the words masked to every fourth bit
(within one such product every base-`16` digit below the top is a count of at most `15` bit pairs,
so bit `4m` of a digit is the parity of its count); the high word is `clmulLow` of the bit
reversals, reversed and shifted; and the reduction is `BF64.reduceWords` rearranged by
`xor`-linearity. So `mulKWord` is `BF64.mul` on words (`ofUInt64_mulKWord`).
-/

namespace LeanCircuitFormal.Words

open LeanCircuit Polynomial BF64 BinaryField

/-! ## Bits as polynomials over `ℕ` -/

/-- Bit `i` of `n`, as `0` or `1`. -/
def bitN (n i : ℕ) : ℕ := (n.testBit i).toNat

theorem bitN_le_one (n i : ℕ) : bitN n i ≤ 1 := Bool.toNat_le _

/-- The bits of `n` below `w`, as a polynomial over `ℕ`. -/
noncomputable def bitsPoly (w n : ℕ) : ℕ[X] := ∑ i ∈ Finset.range w, C (bitN n i) * X ^ i

theorem coeff_bitsPoly (w n i : ℕ) : (bitsPoly w n).coeff i = if i < w then bitN n i else 0 := by
  simp [bitsPoly]

theorem eval_bitsPoly (w n : ℕ) : (bitsPoly w n).eval 2 = n % 2 ^ w := by
  induction w with
  | zero => simp [bitsPoly, Nat.mod_one]
  | succ w ih =>
    rw [bitsPoly, Finset.sum_range_succ, eval_add, ← bitsPoly, ih, Nat.mod_pow_succ]
    have hbit : bitN n w = n / 2 ^ w % 2 := by
      rw [bitN, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ w) with h | h <;> simp [h]
    simp [hbit, mul_comm]

/-- The bits `r, r + 4, …, r + 60` of `n`, as the digits of a polynomial to be read in base `16`. -/
noncomputable def digitPoly (n r : ℕ) : ℕ[X] :=
  ∑ k ∈ Finset.range 16, C (bitN n (r + 4 * k)) * X ^ k

theorem coeff_digitPoly (n r k : ℕ) :
    (digitPoly n r).coeff k = if k < 16 then bitN n (r + 4 * k) else 0 := by
  simp [digitPoly]

theorem coeff_digitPoly_le (n r k : ℕ) : (digitPoly n r).coeff k ≤ 1 := by
  rw [coeff_digitPoly]
  split_ifs
  · exact bitN_le_one _ _
  · exact Nat.zero_le _

/-- `X^r · digitPoly n r (X^4)` holds the bits of `n` below `64` that are `≡ r` modulo `4`. -/
theorem coeff_spread (n r i : ℕ) (hr : r < 4) :
    (X ^ r * expand ℕ 4 (digitPoly n r)).coeff i = if i < 64 ∧ i % 4 = r then bitN n i else 0 := by
  rw [coeff_X_pow_mul', coeff_expand (by norm_num), coeff_digitPoly]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The bits of `n` below `64`, split by residue modulo `4`. -/
theorem bitsPoly_eq_sum (n : ℕ) :
    bitsPoly 64 n = ∑ r ∈ Finset.range 4, X ^ r * expand ℕ 4 (digitPoly n r) := by
  ext i
  rw [coeff_bitsPoly, finsetSum_coeff]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    coeff_spread n _ i (by norm_num : (0 : ℕ) < 4), coeff_spread n _ i (by norm_num : 1 < 4),
    coeff_spread n _ i (by norm_num : 2 < 4), coeff_spread n _ i (by norm_num : 3 < 4)]
  split_ifs <;> omega

/-- A word masked to the bits `≡ r` modulo `4`. -/
theorem and_mask (n M r : ℕ) (hr : r < 4)
    (hM : ∀ i, M.testBit i = decide (i < 64 ∧ i % 4 = r)) :
    n &&& M = 2 ^ r * (digitPoly n r).eval 16 := by
  have hlt : n &&& M < 2 ^ 64 := Nat.lt_pow_two_of_testBit _ fun i hi => by
    simp only [Nat.testBit_and, hM, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact Or.inr fun h => by omega
  have hpoly : bitsPoly 64 (n &&& M) = X ^ r * expand ℕ 4 (digitPoly n r) := by
    ext i
    rw [coeff_bitsPoly, coeff_spread n r i hr]
    simp only [bitN, Nat.testBit_and, hM]
    by_cases h : i < 64 ∧ i % 4 = r
    · simp [h]
    · by_cases h' : i < 64
      · have h'' : i % 4 ≠ r := fun e => h ⟨h', e⟩
        simp [h', h'']
      · simp [h']
  rw [← Nat.mod_eq_of_lt hlt, ← eval_bitsPoly, hpoly, eval_mul, eval_pow, eval_X, expand_eval]
  norm_num

/-! ## Reading a base-`16` digit -/

theorem sum_lt_sixteen_pow (c : ℕ → ℕ) (m : ℕ) (h : ∀ j < m, c j < 16) :
    ∑ j ∈ Finset.range m, c j * 16 ^ j < 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih fun j hj => h j (by omega)
    have h2 : c m ≤ 15 := by have := h m (by omega); omega
    nlinarith [Nat.mul_le_mul_right (16 ^ m) h2]

/-- Bit `4m` of a polynomial read in base `16` is the parity of its coefficient `m`, when the
lower coefficients are digits. -/
theorem testBit_eval_sixteen (R : ℕ[X]) (m : ℕ) (h : ∀ j < m, R.coeff j < 16) :
    (R.eval 16).testBit (4 * m) = decide (R.coeff m % 2 = 1) := by
  rw [eval_eq_sum_range' (n := m + (R.natDegree + 1)) (by omega), Finset.sum_range_add,
    Finset.sum_range_succ']
  set L := ∑ j ∈ Finset.range m, R.coeff j * 16 ^ j
  set H := ∑ x ∈ Finset.range R.natDegree, R.coeff (m + (x + 1)) * 16 ^ x
  have hH : ∑ x ∈ Finset.range R.natDegree, R.coeff (m + (x + 1)) * 16 ^ (m + (x + 1)) =
      16 ^ m * (16 * H) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hL : L < 16 ^ m := sum_lt_sixteen_pow _ m h
  rw [hH, Nat.add_zero, Nat.testBit_eq_decide_div_mod_eq, pow_mul,
    show L + (16 ^ m * (16 * H) + R.coeff m * 16 ^ m) = L + 16 ^ m * (R.coeff m + 16 * H) by ring,
    show (2 : ℕ) ^ 4 = 16 by norm_num, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hL, Nat.zero_add]
  congr 1
  apply propext
  omega

theorem coeff_mul_le (P Q : ℕ[X]) (hP : ∀ k, P.coeff k ≤ 1) (hQ : ∀ k, Q.coeff k ≤ 1) (j : ℕ) :
    (P * Q).coeff j ≤ j + 1 := by
  rw [coeff_mul]
  calc ∑ x ∈ Finset.antidiagonal j, P.coeff x.1 * Q.coeff x.2
      ≤ ∑ _x ∈ Finset.antidiagonal j, 1 :=
        Finset.sum_le_sum fun x _ => by simpa using Nat.mul_le_mul (hP x.1) (hQ x.2)
    _ = j + 1 := by simp

/-! ## The low word -/

/-- A bit as an element of `GF(2)`. -/
def bz (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bz_xor (x y : Bool) : bz (x ^^ y) = bz x + bz y := by
  cases x <;> cases y <;> decide

theorem bz_decide (c : ℕ) : bz (decide (c % 2 = 1)) = (c : ZMod 2) := by
  rw [← ZMod.natCast_mod c 2]
  rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h, bz]

/-- The part of coefficient `p` of the carry-less product from the bits `≡ r` of `a` against the
bits `≡ s` of `b`, counted over `ℕ`. -/
noncomputable def term (a b : UInt64) (r s p : ℕ) : ℕ :=
  (X ^ (r + s) * expand ℕ 4 (digitPoly a.toNat r * digitPoly b.toNat s)).coeff p

theorem term_eq_zero (a b : UInt64) (r s p : ℕ) (h : (r + s) % 4 ≠ p % 4) : term a b r s p = 0 := by
  rw [term, coeff_X_pow_mul', coeff_expand (by norm_num)]
  split_ifs <;> first | rfl | omega

/-- One of the sixteen masked products of `clmulLow`, at a bit of its residue class. -/
theorem bz_testBit_mul (a b Mr Ms : UInt64) (r s p : ℕ) (hr : r < 4) (hs : s < 4)
    (hMr : ∀ i, Mr.toNat.testBit i = decide (i < 64 ∧ i % 4 = r))
    (hMs : ∀ i, Ms.toNat.testBit i = decide (i < 64 ∧ i % 4 = s))
    (hp : p < 64) (hc : (r + s) % 4 = p % 4) :
    bz (((a &&& Mr) * (b &&& Ms)).toNat.testBit p) = (term a b r s p : ZMod 2) := by
  rw [UInt64.toNat_mul, UInt64.toNat_and, UInt64.toNat_and, and_mask _ _ r hr hMr,
    and_mask _ _ s hs hMs, Nat.testBit_mod_two_pow, decide_eq_true hp, Bool.true_and,
    show 2 ^ r * (digitPoly a.toNat r).eval 16 * (2 ^ s * (digitPoly b.toNat s).eval 16) =
      2 ^ (r + s) * (digitPoly a.toNat r * digitPoly b.toNat s).eval 16 by
        rw [eval_mul, pow_add]; ring,
    Nat.testBit_two_pow_mul, term, coeff_X_pow_mul', coeff_expand (by norm_num)]
  by_cases hle : r + s ≤ p
  · obtain ⟨m, hm⟩ : ∃ m, p - (r + s) = 4 * m := ⟨(p - (r + s)) / 4, by omega⟩
    have h4 : 4 ∣ p - (r + s) := by omega
    simp only [hle, h4, ↓reduceIte]
    rw [hm, Nat.mul_div_cancel_left m (by norm_num),
      testBit_eval_sixteen _ m fun j hj => by
        have := coeff_mul_le _ _ (coeff_digitPoly_le a.toNat r) (coeff_digitPoly_le b.toNat s) j
        omega]
    simp only [decide_true, Bool.true_and]
    exact bz_decide _
  · simp [hle, bz]

theorem testBit_mask {M : ℕ} (r : ℕ) (hM : M < 2 ^ 64)
    (h : ∀ i, i < 64 → M.testBit i = decide (i % 4 = r)) (i : ℕ) :
    M.testBit i = decide (i < 64 ∧ i % 4 = r) := by
  by_cases hi : i < 64
  · simp [h i hi, hi]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hM (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hi]

theorem mask0 (i : ℕ) :
    (0x1111111111111111 : UInt64).toNat.testBit i = decide (i < 64 ∧ i % 4 = 0) :=
  testBit_mask 0 (UInt64.toNat_lt _) (by decide) i

theorem mask1 (i : ℕ) :
    ((0x1111111111111111 : UInt64) <<< 1).toNat.testBit i = decide (i < 64 ∧ i % 4 = 1) :=
  testBit_mask 1 (UInt64.toNat_lt _) (by decide) i

theorem mask2 (i : ℕ) :
    ((0x1111111111111111 : UInt64) <<< 2).toNat.testBit i = decide (i < 64 ∧ i % 4 = 2) :=
  testBit_mask 2 (UInt64.toNat_lt _) (by decide) i

theorem mask3 (i : ℕ) :
    ((0x1111111111111111 : UInt64) <<< 3).toNat.testBit i = decide (i < 64 ∧ i % 4 = 3) :=
  testBit_mask 3 (UInt64.toNat_lt _) (by decide) i

/-- Bit `p` of `clmulLow a b`, as the sum of the sixteen residue-class terms. -/
theorem bz_clmulLow (a b : UInt64) (p : ℕ) (hp : p < 64) :
    bz ((clmulLow a b).toNat.testBit p) =
      ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4, (term a b r s p : ZMod 2) := by
  have e00 := bz_testBit_mul a b _ _ 0 0 p (by norm_num) (by norm_num) mask0 mask0 hp
  have e01 := bz_testBit_mul a b _ _ 0 1 p (by norm_num) (by norm_num) mask0 mask1 hp
  have e02 := bz_testBit_mul a b _ _ 0 2 p (by norm_num) (by norm_num) mask0 mask2 hp
  have e03 := bz_testBit_mul a b _ _ 0 3 p (by norm_num) (by norm_num) mask0 mask3 hp
  have e10 := bz_testBit_mul a b _ _ 1 0 p (by norm_num) (by norm_num) mask1 mask0 hp
  have e11 := bz_testBit_mul a b _ _ 1 1 p (by norm_num) (by norm_num) mask1 mask1 hp
  have e12 := bz_testBit_mul a b _ _ 1 2 p (by norm_num) (by norm_num) mask1 mask2 hp
  have e13 := bz_testBit_mul a b _ _ 1 3 p (by norm_num) (by norm_num) mask1 mask3 hp
  have e20 := bz_testBit_mul a b _ _ 2 0 p (by norm_num) (by norm_num) mask2 mask0 hp
  have e21 := bz_testBit_mul a b _ _ 2 1 p (by norm_num) (by norm_num) mask2 mask1 hp
  have e22 := bz_testBit_mul a b _ _ 2 2 p (by norm_num) (by norm_num) mask2 mask2 hp
  have e23 := bz_testBit_mul a b _ _ 2 3 p (by norm_num) (by norm_num) mask2 mask3 hp
  have e30 := bz_testBit_mul a b _ _ 3 0 p (by norm_num) (by norm_num) mask3 mask0 hp
  have e31 := bz_testBit_mul a b _ _ 3 1 p (by norm_num) (by norm_num) mask3 mask1 hp
  have e32 := bz_testBit_mul a b _ _ 3 2 p (by norm_num) (by norm_num) mask3 mask2 hp
  have e33 := bz_testBit_mul a b _ _ 3 3 p (by norm_num) (by norm_num) mask3 mask3 hp
  simp only [clmulLow, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_xor, Nat.testBit_or,
    Nat.testBit_and, Nat.testBit_xor, mask0, mask1, mask2, mask3, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hp4 : p % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hpt : p % 4
  all_goals
    simp only [hp, true_and, Nat.reduceEqDiff, decide_true, decide_false, Bool.and_true,
      Bool.and_false, Bool.or_false, Bool.false_or, bz_xor]
    simp (disch := omega) only [term_eq_zero, Nat.cast_zero, add_zero, zero_add]
  · rw [e00 (by omega), e13 (by omega), e22 (by omega), e31 (by omega)]
  · rw [e01 (by omega), e10 (by omega), e23 (by omega), e32 (by omega)]
  · rw [e02 (by omega), e11 (by omega), e20 (by omega), e33 (by omega)]
  · rw [e03 (by omega), e12 (by omega), e21 (by omega), e30 (by omega)]

/-! ## The carry-less product -/

theorem coeff_toPoly {w : ℕ} (v : BitVec w) (n : ℕ) :
    (toPoly v).coeff n = if n < w then bz (v.getLsbD n) else 0 := by
  rw [toPoly_coeff]
  by_cases h : n < w
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceDIte, ↓reduceIte]

theorem getLsbD_toBitVec (a : UInt64) (n : ℕ) : a.toBitVec.getLsbD n = a.toNat.testBit n := by
  rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec]

theorem toPoly_eq_map (a : UInt64) :
    toPoly a.toBitVec = map (Nat.castRingHom (ZMod 2)) (bitsPoly 64 a.toNat) := by
  ext n
  rw [coeff_toPoly, coeff_map, coeff_bitsPoly, getLsbD_toBitVec]
  by_cases h : n < 64
  · simp only [h, ↓reduceIte, bitN]
    cases a.toNat.testBit n <;> simp [bz]
  · simp [h]

theorem coeff_toPoly_mul (a b : UInt64) (p : ℕ) :
    (toPoly a.toBitVec * toPoly b.toBitVec).coeff p =
      ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4, (term a b r s p : ZMod 2) := by
  rw [toPoly_eq_map, toPoly_eq_map, ← Polynomial.map_mul, coeff_map, bitsPoly_eq_sum,
    bitsPoly_eq_sum, Finset.sum_mul_sum, finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : X ^ r * expand ℕ 4 (digitPoly a.toNat r) * (X ^ s * expand ℕ 4 (digitPoly b.toNat s)) =
      X ^ (r + s) * expand ℕ 4 (digitPoly a.toNat r * digitPoly b.toNat s) := by
    rw [map_mul, pow_add]
    ring
  rw [h]
  rfl

/-- **`clmulLow` is the low word of the carry-less product.** -/
theorem bz_clmulLow_eq_coeff (a b : UInt64) (p : ℕ) (hp : p < 64) :
    bz ((clmulLow a b).toNat.testBit p) = (toPoly a.toBitVec * toPoly b.toBitVec).coeff p := by
  rw [bz_clmulLow a b p hp, coeff_toPoly_mul]

theorem natDegree_toPoly_le (v : BitVec 64) : (toPoly v).natDegree ≤ 63 :=
  natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_toPoly]
    simp only [show ¬ n < 64 by omega, ↓reduceIte]

theorem natDegree_toPoly_mul_le (a b : BitVec 64) : (toPoly a * toPoly b).natDegree ≤ 126 :=
  (natDegree_mul_le).trans (by have := natDegree_toPoly_le a; have := natDegree_toPoly_le b; omega)

/-! ## The high word -/

theorem testBit_cond (x : UInt64) (k : ℕ) (hk : k < 64) :
    (x >>> k.toUInt64 &&& 1 != 0) = x.toNat.testBit k := by
  rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
    UInt64.toNat_shiftRight]
  simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
    Nat.shiftRight_eq_div_pow]

theorem testBit_setBit (r : UInt64) (k i : ℕ) (hk : k < 64) :
    (r ||| (1 : UInt64) <<< (63 - k).toUInt64).toNat.testBit i =
      (r.toNat.testBit i || decide (i = 63 - k)) := by
  have h1 : ((1 : UInt64) <<< (63 - k).toUInt64).toNat = 2 ^ (63 - k) := by
    have : 2 ^ (63 - k) < 18446744073709551616 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 63 k)) (by norm_num)
    simp [Nat.toUInt64, UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show 63 - k < 64 by omega),
      Nat.one_shiftLeft, Nat.mod_eq_of_lt this]
  rw [UInt64.toNat_or, Nat.testBit_or, h1, Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr eq_comm

theorem reverseBits64_testBit (x : UInt64) (i : ℕ) :
    (reverseBits64 x).toNat.testBit i = (decide (i < 64) && x.toNat.testBit (63 - i)) := by
  have key : ∀ (l : List ℕ) (r : UInt64), (∀ k ∈ l, k < 64) →
      (forIn (m := Id) l r fun k s =>
          if (x >>> k.toUInt64 &&& 1 != 0) = true then
            pure (ForInStep.yield (s ||| (1 : UInt64) <<< (63 - k).toUInt64))
          else pure (ForInStep.yield s)).run.toNat.testBit i =
        (r.toNat.testBit i || l.any fun k => decide (i = 63 - k) && x.toNat.testBit k) := by
    intro l
    induction l with
    | nil => intro r _; simp
    | cons k l ih =>
      intro r hl
      have hk : k < 64 := hl k (by simp)
      have hl' : ∀ k ∈ l, k < 64 := fun k' hk' => hl k' (by simp [hk'])
      rw [List.forIn_cons, testBit_cond x k hk]
      cases hb : x.toNat.testBit k
      · simp only [Bool.false_eq_true, ↓reduceIte, Id.run_bind, Id.run_pure]
        rw [ih _ hl']
        simp [hb]
      · simp only [↓reduceIte, Id.run_bind, Id.run_pure]
        rw [ih _ hl', testBit_setBit r k i hk]
        simp [hb, Bool.or_assoc]
  have hs : [:64].size = 64 := rfl
  unfold reverseBits64
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', hs, bind_pure]
  rw [key _ 0 fun k hk => by simp only [List.mem_range'_1] at hk; omega]
  simp only [UInt64.toNat_zero, Nat.zero_testBit, Bool.false_or]
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range'_1, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, ⟨_, hk⟩, rfl, hb⟩
    exact ⟨by omega, by rwa [show 63 - (63 - k) = k by omega]⟩
  · rintro ⟨hi, hb⟩
    exact ⟨63 - i, ⟨by omega, by omega⟩, by omega, hb⟩

theorem toPoly_reverseBits64 (a : UInt64) :
    toPoly (reverseBits64 a).toBitVec = reflect 63 (toPoly a.toBitVec) := by
  ext n
  rw [coeff_toPoly, coeff_reflect, getLsbD_toBitVec, reverseBits64_testBit]
  by_cases h : n < 64
  · rw [revAt_le (by omega), coeff_toPoly, getLsbD_toBitVec]
    simp [h, show 63 - n < 64 by omega]
  · rw [revAt_eq_self_of_lt (by omega), coeff_toPoly]
    simp [h]

/-- The high word of `mulKWord a b`. -/
def hiWord (a b : UInt64) : UInt64 :=
  reverseBits64 (clmulLow (reverseBits64 a) (reverseBits64 b)) >>> 1

/-- **The high word of the carry-less product.** -/
theorem bz_hiWord (a b : UInt64) (p : ℕ) (hp : p < 64) :
    bz ((hiWord a b).toNat.testBit p) = (toPoly a.toBitVec * toPoly b.toBitVec).coeff (64 + p) := by
  rw [hiWord, UInt64.toNat_shiftRight, show (1 : UInt64).toNat % 64 = 1 from rfl,
    Nat.testBit_shiftRight, reverseBits64_testBit]
  by_cases h : p < 63
  · simp only [show 1 + p < 64 by omega, decide_true, Bool.true_and]
    rw [bz_clmulLow_eq_coeff _ _ _ (by omega), toPoly_reverseBits64, toPoly_reverseBits64,
      ← reflect_mul _ _ (natDegree_toPoly_le _) (natDegree_toPoly_le _), coeff_reflect,
      revAt_le (by omega)]
    congr 1
    omega
  · simp only [show ¬ 1 + p < 64 by omega, decide_false, Bool.false_and]
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_toPoly_mul_le _ _) (by omega))]
    rfl

theorem wordsToBitVec_hiWord_clmulLow (a b : UInt64) :
    wordsToBitVec (hiWord a b, clmulLow a b) = carryLessMul (w := 128) a.toBitVec b.toBitVec := by
  apply bitVec_toPoly_injective
  rw [toPoly_carryLessMul _ _ (by norm_num)]
  ext n
  rw [coeff_toPoly, wordsToBitVec, BitVec.getLsbD_append]
  by_cases h : n < 64
  · simp only [show n < 128 by omega, h, ↓reduceIte]
    rw [getLsbD_toBitVec, bz_clmulLow_eq_coeff _ _ _ h]
  · by_cases h' : n < 128
    · simp only [h', h, ↓reduceIte]
      rw [getLsbD_toBitVec, bz_hiWord _ _ _ (by omega)]
      congr 1
      omega
    · simp only [h', ↓reduceIte]
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_toPoly_mul_le _ _) (by omega))]

theorem shiftLeft_xor (x y s : UInt64) : (x ^^^ y) <<< s = (x <<< s) ^^^ (y <<< s) := by
  apply UInt64.toBitVec_inj.mp
  simp [UInt64.toBitVec_xor, UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_xor_distrib]

theorem mulKWord_eq_reduceWords (a b : UInt64) :
    mulKWord a b = reduceWords (hiWord a b) (clmulLow a b) := by
  apply UInt64.toBitVec_inj.mp
  simp only [mulKWord, reduceWords, tailLow, tailHigh, hiWord, shiftLeft_xor, UInt64.toBitVec_xor]
  ac_rfl

/-- **`mulKWord` is the product of `K`.** -/
public theorem ofUInt64_mulKWord (a b : UInt64) :
    K.ofUInt64 (mulKWord a b) = K.ofUInt64 a * K.ofUInt64 b := by
  rw [mulKWord_eq_reduceWords]
  apply BF64.ext
  rw [K.ofUInt64, BF64.toBitVec_ofBitVec, reduceWords_eq, wordsToBitVec_hiWord_clmulLow]
  rfl

/-! ## Powers -/

/-- The square-and-multiply loop of `gpowWord` and `powKWord`. -/
def powLoop (result base exp : UInt64) : UInt64 := Id.run do
  let mut result := result
  let mut base := base
  let mut exp := exp
  while exp > 0 do
    if exp &&& 1 == 1 then
      result := mulKWord result base
    base := mulKWord base base
    exp := exp >>> 1
  return result

theorem gpowWord_eq (e : UInt64) : gpowWord e = powLoop 1 2 (e % 0xFFFFFFFFFFFFFFFF) := rfl

theorem powKWord_eq (a e : UInt64) : powKWord a e = powLoop 1 a e := rfl

theorem forIn_loop {β : Type} (b : β) (f : Unit → β → Id (ForInStep β)) :
    forIn Lean.Loop.mk b f = (do
      match ← f () b with
      | .done v => pure v
      | .yield v => forIn Lean.Loop.mk v f) :=
  Lean.Loop.forIn_eq_of_monadTail

theorem powLoop_eq (r b e : UInt64) :
    powLoop r b e =
      if e > 0 then powLoop (if e &&& 1 == 1 then mulKWord r b else r) (mulKWord b b) (e >>> 1)
      else r := by
  unfold powLoop
  dsimp only
  rw [forIn_loop]
  by_cases h : e > 0
  · by_cases hb : (e &&& 1 == 1) = true <;> simp [h, hb]
  · simp [h]

theorem ofUInt64_powLoop (r b e : UInt64) :
    K.ofUInt64 (powLoop r b e) = K.ofUInt64 r * K.ofUInt64 b ^ e.toNat := by
  suffices h : ∀ n, ∀ r b e : UInt64, e.toNat = n →
      K.ofUInt64 (powLoop r b e) = K.ofUInt64 r * K.ofUInt64 b ^ e.toNat from h _ r b e rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro r b e hn
  rw [powLoop_eq]
  by_cases he : e > 0
  · have hpos : 0 < e.toNat := UInt64.lt_iff_toNat_lt.mp he
    have hs : (e >>> 1).toNat = e.toNat / 2 := by
      simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    have hbit : (e &&& 1 == 1) = decide (e.toNat % 2 = 1) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_and]
      simp [Nat.and_one_is_mod]
    rw [ite_eq_left he, ih _ (by omega) _ _ _ hs, ofUInt64_mulKWord, hs, hbit]
    obtain ⟨m, hm⟩ : ∃ m, e.toNat / 2 = m := ⟨_, rfl⟩
    rcases Nat.mod_two_eq_zero_or_one e.toNat with h2 | h2
    · simp only [h2, zero_ne_one, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hm, show e.toNat = 2 * m by omega]
      ring
    · simp only [h2, decide_true, ↓reduceIte, ofUInt64_mulKWord]
      rw [hm, show e.toNat = 2 * m + 1 by omega]
      ring
  · have he0 : e.toNat = 0 := by
      have : ¬ 0 < e.toNat := fun h => he (UInt64.lt_iff_toNat_lt.mpr h)
      omega
    rw [ite_eq_right he, he0, pow_zero, mul_one]

/-- **`gpowWord e` is `x ^ (e mod (2^64 - 1))`.** -/
public theorem ofUInt64_gpowWord (e : UInt64) :
    K.ofUInt64 (gpowWord e) = K.ofUInt64 2 ^ (e.toNat % (2 ^ 64 - 1)) := by
  rw [gpowWord_eq, ofUInt64_powLoop, UInt64.toNat_mod,
    show (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 from rfl,
    show K.ofUInt64 1 = 1 from rfl, one_mul]

/-- **`powKWord a e` is `a ^ e`.** -/
public theorem ofUInt64_powKWord (a e : UInt64) : K.ofUInt64 (powKWord a e) = K.ofUInt64 a ^ e.toNat := by
  rw [powKWord_eq, ofUInt64_powLoop, show K.ofUInt64 1 = 1 from rfl, one_mul]

/-! ## Shifts without overflow -/

theorem toBitVec_mul_two_pow (a k : ℕ) :
    (a * 2 ^ k).toUInt64.toBitVec = a.toUInt64.toBitVec <<< k := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

/-- **Multiplying by `x^k` without overflow is the integer shift.** -/
public theorem ofUInt64_mul_two_pow {a k : ℕ} (h : a * 2 ^ k < 2 ^ 64) :
    K.ofUInt64 (a * 2 ^ k).toUInt64 = K.ofUInt64 a.toUInt64 * K.ofUInt64 2 ^ k := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [zero_mul, show K.ofUInt64 (0 : ℕ).toUInt64 = 0 from rfl, zero_mul]
  have hk : k < 64 := by
    by_contra hk
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hk)
    nlinarith
  have hak : a.toUInt64.toBitVec.toNat < 2 ^ (64 - k) := by
    have h64 : 2 ^ 64 = 2 ^ (64 - k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
    have ha' : a < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_right a (by positivity)) h
    have hcast : a.toUInt64.toBitVec.toNat = a := by
      simp only [Nat.toUInt64, UInt64.toNat_toBitVec]
      exact Nat.mod_eq_of_lt ha'
    rw [hcast]
    exact Nat.lt_of_mul_lt_mul_right (h64 ▸ h)
  apply BF64.toQuot_injective
  rw [toQuot_mul, toQuot_npow]
  simp only [toQuot, toPolyBF64, K.ofUInt64, toBitVec_ofBitVec]
  have h2 : toPoly (2 : UInt64).toBitVec = X := by
    have := toPoly_one_shiftLeft (w := 64) 1 (by norm_num)
    rw [pow_one] at this
    exact this
  rw [toBitVec_mul_two_pow, toPoly_shiftLeft_no_overflow _ hak (by omega), h2, map_mul, map_pow]

end LeanCircuitFormal.Words
