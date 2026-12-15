module

public import Statement.HashSignatures
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# The digit sum

The statement sums the digits of a word over `Fin n` as a list (`HashSig.digitSum`), the proofs with
Mathlib's `∑` (`digitSum_eq_sum`).
-/

namespace Common

/-- A word's digit sum is Mathlib's sum of its digits. -/
theorem digitSum_eq_sum {n : ℕ} (word : Fin n → HashSig.WinternitzDigit) :
    HashSig.digitSum word = ∑ i, (word i).val := by
  rw [HashSig.digitSum, List.sum_ofFn]

end Common
