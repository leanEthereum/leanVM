module

public import NativeRustc.Xmss.Model
public import NativeRustc.HashBytes
public import NativeRustc.Sphincs.Codeword
public import Spec.Schemes.LeanXmss

/-!
# `codeword` is the statement's codeword test

`is_codeword`'s count of the low bits plus twice the high bits of a lane's digits is their sum
(`digitSum_eq`), so the three lanes of a digest's first 18 bytes, the third shifted past its zero
bytes, sum the 72 digits of those bytes (`isCodeword_valueLanes`). In each byte the statement's
digits (`HashSig.base2b` of the digest, 2 bits each, the most significant first) are the same
digits in the other order (`digit_eq`), so `codeword` is the statement's test with the digits of
`digits` (`codeword_eq`, `digits_eq_hash`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open NativeRustc.Keccak Native.Keccak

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

/-- The lanes of a digest of at least 18 bytes: the number of its first 18 bytes, in 64-bit
words, the last its 16 high bits. -/
theorem valueLanes_eq {bytes : List UInt8} (h : 18 ≤ bytes.length) :
    valueLanes bytes =
      [(leNat (bytes.take 18)).toUInt64, (leNat (bytes.take 18) / 2 ^ 64).toUInt64,
        (leNat (bytes.take 18) / 2 ^ 128).toUInt64] := by
  have hl18 : (bytes.take 18).length = 18 := by simp [h]
  have hb : leNat (bytes.take 18 ++ List.replicate 6 0) = leNat (bytes.take 18) := by
    rw [leNat_append, show leNat (List.replicate 6 (0 : UInt8)) = 0 from rfl, Nat.mul_zero,
      Nat.add_zero]
  have hl : (bytes.take 18 ++ List.replicate 6 0).length = 24 := by simp [hl18]
  have lane : ∀ k ≤ 24, (leNat (((bytes.take 18 ++ List.replicate 6 0).drop k).take 8)).toUInt64 =
      (leNat (bytes.take 18) / 256 ^ k).toUInt64 := by
    intro k hk
    apply UInt64.toNat_inj.mp
    rw [Nat.toUInt64_eq, Nat.toUInt64_eq, UInt64.toNat_ofNat', UInt64.toNat_ofNat', leNat_take,
      leNat_drop _ (by omega), hb, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num, Nat.mod_mod]
  have l0 := lane 0 (by omega)
  have l1 := lane 8 (by omega)
  have l2 := lane 16 (by omega)
  simp only [valueLanes, List.range_succ, List.range_zero, List.nil_append]
  norm_num at l0 l1 l2 ⊢
  exact ⟨l0, l1, l2⟩

/-- **`is_codeword` of the lanes sums the 72 digits of the digest's first 18 bytes.** -/
theorem isCodeword_valueLanes {bytes : List UInt8} (h : 18 ≤ bytes.length) :
    isCodeword (valueLanes bytes) = (digitSumNat (leNat (bytes.take 18)) 72 == 147) := by
  have hD : leNat (bytes.take 18) < 2 ^ 144 := by
    have := leNat_lt (bytes.take 18)
    rwa [show (bytes.take 18).length = 18 by simp [h], show (256 : Nat) ^ 18 = 2 ^ 144 by norm_num] at this
  rw [valueLanes_eq h]
  generalize leNat (bytes.take 18) = N at hD ⊢
  have hc : ((N / 2 ^ 128).toUInt64 <<< (48 : UInt64)).toNat = N / 4 ^ 64 * 4 ^ 24 := by
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
    norm_num
    omega
  have ha : digitSumNat N.toUInt64.toNat 32 = digitSumNat N 32 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', show (2 : Nat) ^ 64 = 4 ^ 32 by norm_num,
      digitSumNat_mod _ le_rfl]
  have hb : digitSumNat (N / 2 ^ 64).toUInt64.toNat 32 = digitSumNat (N / 4 ^ 32) 32 := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', show (2 : Nat) ^ 64 = 4 ^ 32 by norm_num,
      digitSumNat_mod _ le_rfl]
  have hcs : digitSumNat (N / 4 ^ 64 * 4 ^ 24) 32 = digitSumNat (N / 4 ^ 32 / 4 ^ 32) 8 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact digitSumNat_mul_pow _ 24 8
  rw [isCodeword, digitSum_eq, digitSum_eq, digitSum_eq, hc, ha, hb, hcs,
    show 72 = 32 + (32 + 8) from rfl, digitSumNat_add, digitSumNat_add, Nat.add_assoc]

/-- Byte `k` of a little-endian number. -/
theorem leNat_div_mod (b : List UInt8) {k : Nat} (hk : k < b.length) :
    leNat b / 256 ^ k % 256 = b[k].toNat := by
  rw [← leNat_drop b hk.le, List.drop_eq_getElem_cons hk, leNat_cons]
  have := b[k].toNat_lt
  omega

/-- A digit of a byte: `(b >> s) & 3` for `s = 6 - 2 r`. -/
theorem digit_toNat (b : UInt8) {r : Nat} (hr : r < 4) :
    ((b >>> (6 - 2 * r).toUInt8) &&& 3).toNat = b.toNat / 4 ^ (3 - r) % 4 := by
  have h3 : ∀ n : Nat, n &&& 3 = n % 4 := fun n ↦ Nat.and_two_pow_sub_one_eq_mod n 2
  interval_cases r <;>
    simp [UInt8.toNat_and, UInt8.toNat_shiftRight, Nat.toUInt8, UInt8.toNat_ofNat, h3,
      Nat.shiftRight_eq_div_pow]

/-- **The statement's digit `i`** of a 32-byte hash, a 2-bit digit of byte `i / 4`, is the
digit `4 (i / 4) + 3 - i % 4` of the number of its first 18 bytes, and `digits`'. -/
theorem digit_eq (h : List UInt8) (hh : h.length = 32) {i : Nat} (hi : i < 72) :
    _root_.HashSig.ofBigEndian h / 2 ^ (256 - 2 * (i + 1)) % 4 =
      ((digits h)[i]'(by simp [digits]; omega)).toNat := by
  have hb := NativeRustc.Sphincs.ofBigEndian_div_mod h hh (q := i / 4) (by omega)
  rw [show 32 - 1 - i / 4 = 31 - i / 4 by omega] at hb
  have hs : 256 - 2 * (i + 1) = 8 * (31 - i / 4) + 2 * (3 - i % 4) := by omega
  simp only [digits, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i / 4 < h.length by omega), Option.getD_some]
  rw [digit_toNat _ (Nat.mod_lt _ (by omega)), ← hb, hs, pow_add, pow_mul, pow_mul,
    ← Nat.div_div_eq_div_mul]
  have h256 : (2 : Nat) ^ 8 = 256 := rfl
  rw [h256, show (2 : Nat) ^ 2 = 4 from rfl]
  generalize _root_.HashSig.ofBigEndian h / 256 ^ (31 - i / 4) = X
  have hk : 3 - i % 4 ≤ 3 := by omega
  generalize 3 - i % 4 = k at hk ⊢
  interval_cases k <;> norm_num <;> omega

/-- **`digits`' digits are the statement's** `base2b` of a 32-byte hash. -/
theorem digits_eq_hash (h : List UInt8) (hh : h.length = 32) :
    _root_.HashSig.base2b h 2 _root_.LeanXmss.chainCount = (digits h).map UInt8.toNat := by
  rw [show _root_.LeanXmss.chainCount = 72 from rfl]
  apply List.ext_getElem (by simp [digits, _root_.HashSig.base2b])
  intro i h1 h2
  have hi : i < 72 := by simpa [_root_.HashSig.base2b] using h1
  simp only [_root_.HashSig.base2b, hh, List.getElem_map, List.getElem_range]
  exact digit_eq h hh hi

/-- Digit `4 (i / 4) + 3 - i % 4` of the number of the first 18 bytes is `digits`' digit `i`. -/
theorem digit_eq_leNat (h : List UInt8) (hh : h.length = 32) {i : Nat} (hi : i < 72) :
    leNat (h.take 18) / 4 ^ (4 * (i / 4) + (3 - i % 4)) % 4 =
      ((digits h)[i]'(by simp [digits]; omega)).toNat := by
  have hq : i / 4 < 18 := by omega
  have hl : i / 4 < (h.take 18).length := by simp; omega
  have hb := leNat_div_mod (h.take 18) hl
  rw [List.getElem_take] at hb
  simp only [digits, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i / 4 < h.length by omega), Option.getD_some]
  rw [digit_toNat _ (Nat.mod_lt _ (by omega)), ← hb, pow_add, pow_mul,
    show (4 : Nat) ^ 4 = 256 by norm_num, ← Nat.div_div_eq_div_mul]
  generalize leNat (h.take 18) / 256 ^ (i / 4) = X
  have hk : 3 - i % 4 ≤ 3 := by omega
  generalize 3 - i % 4 = k at hk ⊢
  interval_cases k <;> norm_num <;> omega

/-- A sum over `List.range`. -/
theorem sum_range_map (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- **The sum of `digits` is the digit sum of the number of the first 18 bytes.** -/
theorem sum_digits (h : List UInt8) (hh : h.length = 32) :
    ((digits h).map UInt8.toNat).sum = digitSumNat (leNat (h.take 18)) 72 := by
  have : (digits h).map UInt8.toNat =
      (List.range 72).map fun i ↦ leNat (h.take 18) / 4 ^ (4 * (i / 4) + (3 - i % 4)) % 4 := by
    apply List.ext_getElem (by simp [digits])
    intro i h1 h2
    have hi : i < 72 := by simpa [digits] using h1
    simp only [List.getElem_map, List.getElem_range]
    exact (digit_eq_leNat h hh hi).symm
  rw [this, sum_range_map, digitSumNat]
  refine Finset.sum_nbij' (fun i ↦ 4 * (i / 4) + (3 - i % 4)) (fun i ↦ 4 * (i / 4) + (3 - i % 4))
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;> intro a ha <;> simp only [Finset.mem_range] at ha ⊢ <;> omega

/-- **`codeword` is the statement's test** that the digits sum to `T`. -/
theorem codeword_eq (h : List UInt8) (hh : h.length = 32) :
    codeword h = if (_root_.HashSig.base2b h 2 _root_.LeanXmss.chainCount).sum = _root_.LeanXmss.targetSum
      then some (digits h) else none := by
  rw [digits_eq_hash h hh, sum_digits h hh, codeword, isCodeword_valueLanes (by omega)]
  simp only [_root_.LeanXmss.targetSum, beq_iff_eq]
  split_ifs <;> simp_all

end NativeRustc.Xmss
