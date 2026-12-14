module

public import NativeRustc.Xmss.Model
public import NativeRustc.Digest
public import Spec.Schemes.LeanXmss

/-!
# `codeword` is the statement's codeword test

`is_codeword`'s count of the low bits plus twice the high bits of a lane's digits is their sum
(`digitSum_eq`), so the three lanes of a digest's first 18 bytes, the third shifted past its zero
bytes, sum the 72 digits of the digest (`isCodeword_valueLanes`): in whatever order, the
statement's (`digitSum_digestDigits`). On a digest whose first 18 bytes are those of `D`, `codeword`
is `LeanXmss.Codeword.decode`'s test (`isCodeword_iff`, `codeword_eq`), and its digits are
`digestDigits D` (`getD_digits`). The lanes read a little-endian number's leading and trailing
bytes (`NativeRustc.leNat_take`, `NativeRustc.leNat_drop`).
-/

@[expose] public section

namespace NativeRustc

/-- The number of the first `m` bytes: the number modulo `256^m`. -/
theorem leNat_take (b : List UInt8) (m : Nat) : leNat (b.take m) = leNat b % 256 ^ m := by
  by_cases hm : m ≤ b.length
  · have hl : (b.take m).length = m := by simp [hm]
    conv_rhs => rw [← List.take_append_drop m b, leNat_append, hl]
    have := leNat_lt (b.take m)
    rw [hl] at this
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  · rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt
      (lt_of_lt_of_le (leNat_lt b) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The number of the bytes from `k`: the number divided by `256^k`. -/
theorem leNat_drop (b : List UInt8) {k : Nat} (hk : k ≤ b.length) :
    leNat (b.drop k) = leNat b / 256 ^ k := by
  have hl : (b.take k).length = k := by simp [hk]
  conv_rhs => rw [← List.take_append_drop k b, leNat_append, hl]
  have := leNat_lt (b.take k)
  rw [hl] at this
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]

end NativeRustc

namespace NativeRustc.Xmss

open HashSig LeanXmss

/-- The sum of the `n` low base-4 digits of `x`. -/
def digitSumNat (x n : Nat) : Nat := ∑ k ∈ Finset.range n, x / 4 ^ k % 4

theorem digitSumNat_add (x m n : Nat) :
    digitSumNat x (m + n) = digitSumNat x m + digitSumNat (x / 4 ^ m) n := by
  rw [digitSumNat, Finset.sum_range_add, digitSumNat, digitSumNat]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_add, Nat.div_div_eq_div_mul]

/-- The `n` low digits are those of `x` modulo `4^m`, `n ≤ m`. -/
theorem digitSumNat_mod (x : Nat) {m n : Nat} (h : n ≤ m) :
    digitSumNat (x % 4 ^ m) n = digitSumNat x n := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [show 4 ^ m = 4 ^ k * 4 ^ (m - k) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 4 (by omega))]

/-- `j` zero digits below `y`. -/
theorem digitSumNat_mul_pow (y j n : Nat) : digitSumNat (y * 4 ^ j) (j + n) = digitSumNat y n := by
  rw [digitSumNat_add, ← digitSumNat_mod _ le_rfl, Nat.mul_mod_left,
    Nat.mul_div_cancel _ (by positivity)]
  simp [digitSumNat]

/-- `LOW`'s bits: the even ones. -/
theorem testBit_low : ∀ j < 64, low.toNat.testBit j = decide (j % 2 = 0) := by decide +kernel

/-- `!LOW`'s bits: the odd ones. -/
theorem testBit_notLow : ∀ j < 64, (~~~low).toNat.testBit j = decide (j % 2 = 1) := by
  decide +kernel

/-- A sum over `2 n` terms in pairs. -/
theorem sum_range_pairs (f : Nat → Nat) : ∀ n,
    ∑ j ∈ Finset.range (2 * n), f j = ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1))
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_pairs f n, Finset.sum_range_succ, Nat.add_assoc]

/-- A digit is its low bit plus twice its high bit. -/
theorem digit_bits (d i : Nat) :
    (d.testBit (2 * i)).toNat + 2 * (d.testBit (2 * i + 1)).toNat = d / 4 ^ i % 4 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, pow_succ,
    ← Nat.div_div_eq_div_mul, pow_mul]
  norm_num
  generalize d / 4 ^ i = y
  by_cases h1 : y % 2 = 1 <;> by_cases h2 : y / 2 % 2 = 1 <;> simp [h1, h2] <;> omega

/-- **`digit_sum` is the sum of a lane's 32 digits.** -/
theorem digitSum_eq (w : UInt64) : digitSum w = digitSumNat w.toNat 32 := by
  have h : ∀ j ∈ Finset.range 64, ((w &&& low).toNat.testBit j).toNat +
      2 * ((w &&& ~~~low).toNat.testBit j).toNat =
      (w.toNat.testBit j && decide (j % 2 = 0)).toNat +
        2 * (w.toNat.testBit j && decide (j % 2 = 1)).toNat :=
    fun j hj ↦ by
      rw [Finset.mem_range] at hj
      rw [UInt64.toNat_and, UInt64.toNat_and, Nat.testBit_and, Nat.testBit_and, testBit_low j hj,
        testBit_notLow j hj]
  rw [digitSum, countOnes, countOnes, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl h, show 64 = 2 * 32 from rfl, sum_range_pairs, digitSumNat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← digit_bits]
  have h0 : 2 * i % 2 = 0 := by omega
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  simp [h0, h1]

/-- The lanes of a digest whose first 18 bytes are `D`'s: `D`'s words, the last its 16 high
bits. -/
theorem valueLanes_eq {bytes : List UInt8} {D : Digest} (h : bytes.take 18 = le18 D) :
    valueLanes bytes =
      [D.toNat.toUInt64, (D.toNat / 2 ^ 64).toUInt64, (D.toNat / 2 ^ 128).toUInt64] := by
  have hb : leNat (le18 D ++ List.replicate 6 0) = D.toNat := by
    rw [leNat_append, leNat_le18, show leNat (List.replicate 6 (0 : UInt8)) = 0 from rfl,
      Nat.mul_zero, Nat.add_zero]
  have hl : (le18 D ++ List.replicate 6 0).length = 24 := by simp [length_le18]
  have lane : ∀ k ≤ 24, (leNat (((le18 D ++ List.replicate 6 0).drop k).take 8)).toUInt64 =
      (D.toNat / 256 ^ k).toUInt64 := by
    intro k hk
    apply UInt64.toNat_inj.mp
    rw [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat', leNat_take,
      leNat_drop _ (by omega), hb, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num, Nat.mod_mod]
  simp only [valueLanes, h, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, List.cons_append, lane _ (by omega : 8 * 0 ≤ 24),
    lane _ (by omega : 8 * 1 ≤ 24), lane _ (by omega : 8 * 2 ≤ 24)]
  norm_num

/-- **`is_codeword` of the lanes sums the 72 digits of the digest's first 18 bytes.** -/
theorem isCodeword_valueLanes {bytes : List UInt8} {D : Digest} (h : bytes.take 18 = le18 D) :
    isCodeword (valueLanes bytes) = (digitSumNat D.toNat 72 == 147) := by
  have hD : D.toNat < 2 ^ 144 := D.isLt
  have hc : ((D.toNat / 2 ^ 128).toUInt64 <<< (48 : UInt64)).toNat = D.toNat / 4 ^ 64 * 4 ^ 24 := by
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    norm_num
    omega
  have ha : digitSumNat D.toNat.toUInt64.toNat 32 = digitSumNat D.toNat 32 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', show (2 : Nat) ^ 64 = 4 ^ 32 by norm_num,
      digitSumNat_mod _ le_rfl]
  have hb : digitSumNat (D.toNat / 2 ^ 64).toUInt64.toNat 32 = digitSumNat (D.toNat / 4 ^ 32) 32 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', show (2 : Nat) ^ 64 = 4 ^ 32 by norm_num,
      digitSumNat_mod _ le_rfl]
  have hcs : digitSumNat (D.toNat / 4 ^ 64 * 4 ^ 24) 32 = digitSumNat (D.toNat / 4 ^ 32 / 4 ^ 32) 8 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact digitSumNat_mul_pow _ 24 8
  rw [valueLanes_eq h, isCodeword, digitSum_eq, digitSum_eq, digitSum_eq, hc, ha, hb, hcs,
    show 72 = 32 + (32 + 8) from rfl, digitSumNat_add, digitSumNat_add, Nat.add_assoc]

/-- A digit of `digestDigits` as a number: digit `4 q + r` is base-4 digit `4 q + 3 - r`. -/
theorem digestDigits_val {n : Nat} (D : Digest) (i : Fin n) :
    (digestDigits D i).val = D.toNat / 4 ^ (4 * (i.val / 4) + (3 - i.val % 4)) % 4 := by
  rw [digestDigits, BitVec.val_toFin, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    show 8 * (i.val / 4) + 6 - 2 * (i.val % 4) = 2 * (4 * (i.val / 4) + (3 - i.val % 4)) by
      omega, pow_mul]
  rfl

/-- **The statement's digit sum is the sum of the digest's 72 base-4 digits.** -/
theorem digitSum_digestDigits (D : Digest) :
    HashSig.digitSum (digestDigits (n := chainCount) D) = digitSumNat D.toNat 72 := by
  rw [HashSig.digitSum, List.sum_ofFn]
  simp only [digestDigits_val]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ D.toNat / 4 ^ (4 * (i / 4) + (3 - i % 4)) % 4) chainCount,
    digitSumNat]
  refine Finset.sum_nbij' (fun i ↦ 4 * (i / 4) + (3 - i % 4)) (fun i ↦ 4 * (i / 4) + (3 - i % 4))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;> intro a ha <;> simp only [Finset.mem_range, chainCount] at ha ⊢ <;> omega

/-- **`is_codeword` is `Codeword.Valid`** of the digest's first 18 bytes. -/
theorem isCodeword_iff {bytes : List UInt8} {D : Digest} (h : bytes.take 18 = le18 D) :
    isCodeword (valueLanes bytes) = true ↔ Codeword.Valid D := by
  rw [isCodeword_valueLanes h, beq_iff_eq, Codeword.Valid, digitSum_digestDigits, targetSum]

/-- **`codeword` is `Codeword.decode`'s test**, with the digits of `digits`. -/
theorem codeword_eq {bytes : List UInt8} {D : Digest} (h : bytes.take 18 = le18 D) :
    codeword bytes = if Codeword.Valid D then some (digits bytes) else none := by
  rw [codeword]
  by_cases hv : Codeword.Valid D
  · rw [ite_eq_left ((isCodeword_iff h).mpr hv), ite_eq_left hv]
  · rw [ite_eq_right (mt (isCodeword_iff h).mp hv), ite_eq_right hv]

/-- **Digit `i` of `digits`** is the statement's. -/
theorem getD_digits {bytes : List UInt8} {D : Digest} (h : bytes.take 18 = le18 D) {i : Nat}
    (hi : i < 72) :
    ((digits bytes).getD i 0).toNat = (digestDigits (n := chainCount) D ⟨i, hi⟩).val := by
  have hq : i / 4 < 18 := by omega
  have hbyte : (bytes.getD (i / 4) 0).toNat = D.toNat / 256 ^ (i / 4) % 256 := by
    have hl : i / 4 < (le18 D).length := by rw [length_le18]; exact hq
    rw [← leNat_le18, leNat_div_mod _ hl, List.getD_eq_getElem?_getD,
      ← List.getElem?_take_of_lt hq, h, List.getElem?_eq_getElem hl, Option.getD_some]
  rw [digestDigits_val, digits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some, UInt8.toNat_and,
    UInt8.toNat_shiftRight, hbyte, show 4 * (i / 4) + (3 - i % 4) = 4 * (i / 4) + (3 - i % 4) from rfl,
    pow_add, pow_mul, show (4 : Nat) ^ 4 = 256 by norm_num, ← Nat.div_div_eq_div_mul]
  generalize D.toNat / 256 ^ (i / 4) = y
  have : i % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases (by omega : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3) with hr | hr | hr | hr <;>
    simp only [hr, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow,
      show (3 : UInt8).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] <;>
    norm_num <;> omega

end NativeRustc.Xmss
