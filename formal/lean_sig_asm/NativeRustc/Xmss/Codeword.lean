module

public import NativeRustc.Xmss.Model
public import NativeRustc.Digest
public import Statement.LeanXmss

/-!
# `codeword` is the statement's codeword test

On a digest whose first 20 bytes are those of `D`, the digits of `digits` are `digestDigits D`
(`getD_digits`), so their sum is the statement's (`sum_digits`), and `codeword` is
`LeanXmss.Codeword.decode`'s test (`codeword_eq`). A little-endian number's leading and trailing
bytes are `NativeRustc.leNat_take` and `NativeRustc.leNat_drop`.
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

/-- A digit of `digestDigits` as a number: digit `4 q + r` is base-4 digit `4 q + 3 - r`. -/
theorem digestDigits_val {n : Nat} (D : Digest) (i : Fin n) :
    (digestDigits D i).val = D.toNat / 4 ^ (4 * (i.val / 4) + (3 - i.val % 4)) % 4 := by
  rw [digestDigits, BitVec.val_toFin, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    show 8 * (i.val / 4) + 6 - 2 * (i.val % 4) = 2 * (4 * (i.val / 4) + (3 - i.val % 4)) by
      omega, pow_mul]
  rfl

/-- **Digit `i` of `digits`** is the statement's. -/
theorem getD_digits {bytes : List UInt8} {D : Digest} (h : bytes.take 20 = le20 D) {i : Nat}
    (hi : i < 80) :
    ((digits bytes).getD i 0).toNat = (digestDigits (n := chainCount) D ⟨i, hi⟩).val := by
  have hq : i / 4 < 20 := by omega
  have hbyte : (bytes.getD (i / 4) 0).toNat = D.toNat / 256 ^ (i / 4) % 256 := by
    have hl : i / 4 < (le20 D).length := by rw [length_le20]; exact hq
    rw [← leNat_le20, leNat_div_mod _ hl, List.getD_eq_getElem?_getD,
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

/-- **The sum of `digits`** is the statement's digit sum. -/
theorem sum_digits {bytes : List UInt8} {D : Digest} (h : bytes.take 20 = le20 D) :
    ((digits bytes).map UInt8.toNat).sum = HashSig.digitSum (digestDigits (n := chainCount) D) := by
  rw [HashSig.digitSum]
  congr 1
  apply List.ext_getElem (by simp [digits, chainCount])
  intro i h1 h2
  have hi : i < 80 := by simpa [digits] using h1
  rw [List.getElem_ofFn, ← getD_digits h hi, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa [digits] using h1), Option.getD_some, List.getElem_map]

/-- **`codeword` is `Codeword.decode`'s test**, with the digits of `digits`. -/
theorem codeword_eq {bytes : List UInt8} {D : Digest} (h : bytes.take 20 = le20 D) :
    codeword bytes = if Codeword.Valid D then some (digits bytes) else none := by
  rw [codeword, sum_digits h]
  unfold Codeword.Valid targetSum
  by_cases hv : HashSig.digitSum (digestDigits (n := chainCount) D) = 160
  · simp [hv]
  · simp [hv]

end NativeRustc.Xmss
