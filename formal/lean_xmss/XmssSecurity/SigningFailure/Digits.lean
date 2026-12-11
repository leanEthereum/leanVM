module

public import LeanXmss.Code
import Mathlib.SetTheory.Cardinal.Finite

/-! # The number of accepted packed message digests

FIPS 205 reads the two-bit digits in most-significant-first order within each byte. Every bit
therefore belongs to exactly one of the 72 decoded digits.
-/

public section

namespace LeanXmss.Codeword
open HashSig Common.Codeword

private theorem digits_injective : Function.Injective (digestDigits (n := chainCount)) := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  change b < 144 at hb
  let i : ChainIndex := ⟨4 * (b / 8) + (3 - b % 8 / 2), by change _ < 72; omega⟩
  have atDigit := congrFun h i
  change (x.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).toFin =
    (y.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).toFin at atDigit
  have atBit := congrArg (fun d : Fin 4 ↦ ((⟨d⟩ : BitVec 2).getLsbD (b % 2))) atDigit
  have pos : (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) + b % 2 = b := by dsimp [i]; omega
  change ((x.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).getLsbD (b % 2)) =
    ((y.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).getLsbD (b % 2)) at atBit
  simpa only [BitVec.getLsbD_extractLsb', show b % 2 < 2 by omega, decide_true, Bool.true_and, pos] using atBit

/-- The packed format accepts exactly as many digests as there are words of the target sum. -/
theorem card_valid : Nat.card {d : Digest // Valid d} =
    171599407929672932648141304823101934536 := by
  classical
  have same : Fintype.card Digest = Fintype.card Encoding := by
    change Fintype.card (BitVec 144) = Fintype.card (Fin 72 → Fin 4)
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bitVec]
    decide
  let e := Equiv.ofBijective (digestDigits (n := chainCount))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨digits_injective, same⟩)
  have h (d : Digest) : Valid d ↔ (∑ i, (e d i).val) = targetSum := by
    change digitSum (digestDigits d : Encoding) = _ ↔ (∑ i : ChainIndex, (digestDigits d i).val) = _
    rw [digitSum, List.sum_ofFn]
  rw [Nat.card_congr (e.subtypeEquiv (q := fun w : Encoding ↦ (∑ i, (w i).val) = targetSum) h),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact codeCount_target

end LeanXmss.Codeword
