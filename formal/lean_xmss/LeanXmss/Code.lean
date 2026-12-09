module

public import Statement.LeanXmss
public import Common.Codeword
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# The codewords

A digest is a codeword when its `v = 72` base-4 digits, all of its bits, sum to `T = 147`. Its
digits determine it (`eq_of_encoding_eq`), so codewords and digit words of sum `T` are in bijection,
and there are `[z^147](1 + z + z^2 + z^3)^72` of them (`codeCount_target`, a digit of a power by
`Common.Codeword.codeCount_eq_digit_of_lt`).
-/

open Finset

namespace LeanXmss.Codeword

open HashSig (WinternitzDigit chainLength winternitzBits)
open Common.Codeword

private abbrev radix : Nat := 2 ^ 145

private theorem weight_eq : (∑ d : WinternitzDigit, radix ^ d.val) = (radix ^ 4 - 1) / (radix - 1) := by decide

/-- `[z^147](1 + z + z^2 + z^3)^72`. -/
theorem codeCount_target :
    codeCount chainLength chainCount targetSum = 171599407929672932648141304823101934536 := by
  rw [codeCount_eq_digit_of_lt (B := radix) (by decide) (by decide) _ (by decide), weight_eq]
  decide

/-! ### Codewords are digit words -/

/-- The value of digit `j` of a word, `0` past `v`. -/
def wordDigit (x : Encoding) (j : Nat) : Nat :=
  if h : j < chainCount then (x ⟨j, h⟩).val else 0

theorem wordDigit_lt (x : Encoding) (j : Nat) : wordDigit x j < 4 := by
  unfold wordDigit
  split
  · exact (x _).isLt
  · decide

/-- `Σ_j x_j 4^j`. -/
def packNat (x : Encoding) : Nat := ∑ j ∈ range chainCount, wordDigit x j * 4 ^ j

theorem packNat_lt (x : Encoding) : packNat x < 2 ^ 144 :=
  sum_digits_lt 4 (by decide) (wordDigit x) (wordDigit_lt x) chainCount

/-- The digest of a word. -/
def pack (x : Encoding) : Digest := BitVec.ofNat 144 (packNat x)

theorem toNat_pack (x : Encoding) : (pack x).toNat = packNat x := by
  rw [pack, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (packNat_lt x)]

theorem digit_val (d : Digest) (i : ChainIndex) :
    (digestDigits d i).val = d.toNat / 4 ^ i.val % 4 := by
  simp [digestDigits, BitVec.extractLsb', winternitzBits, Nat.shiftRight_eq_div_pow, pow_mul]

/-- A digest is the digest of its digits. -/
theorem pack_encoding (d : Digest) : pack (digestDigits d) = d := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_pack]
  have hlt : d.toNat < 4 ^ chainCount := by
    have := d.isLt
    simpa [chainCount, show (4 : Nat) ^ 72 = 2 ^ 144 by decide] using this
  rw [← sum_digits_eq 4 (by decide) chainCount d.toNat hlt, packNat]
  apply Finset.sum_congr rfl
  intro j hj
  rw [wordDigit, dite_eq_left (Finset.mem_range.mp hj), digit_val]

/-- Two digests with the same digits are the same digest. -/
theorem eq_of_encoding_eq {d d' : Digest}
    (h : (digestDigits d : Encoding) = digestDigits d') : d = d' := by
  rw [← pack_encoding d, ← pack_encoding d', h]

/-- Reading all 72 digits of a packed word recovers the word. -/
theorem digestDigits_pack (word : Encoding) : digestDigits (pack word) = word := by
  funext i
  apply Fin.ext
  rw [digit_val, toNat_pack, packNat, digit_of_sum 4 (by decide) _ (wordDigit_lt word) _ _ i.isLt]
  exact dite_eq_left i.isLt

/-- The exact number of 144-bit digests accepted by the signer's codeword check. -/
theorem card_valid : Nat.card {d : Digest // Valid d} =
    171599407929672932648141304823101934536 := by
  classical
  let e : Digest ≃ Encoding := ⟨digestDigits, pack, pack_encoding, digestDigits_pack⟩
  have h (d : Digest) : Valid d ↔ (∑ i, (e d i).val) = targetSum := Iff.rfl
  rw [Nat.card_congr (e.subtypeEquiv (q := fun w : Encoding ↦ (∑ i, (w i).val) = targetSum) h),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact codeCount_target

end LeanXmss.Codeword
