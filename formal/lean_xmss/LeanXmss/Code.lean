module

public import LeanXmss.Scheme
public import Common.Codeword

@[expose] public section

/-!
# The codewords

A digest is a codeword when its `v = 72` base-4 digits, all of its bits, sum to `T = 147`. The
digit words of sum `T` number `[z^147](1 + z + z^2 + z^3)^72` (`codeCount_target`, a digit of a
power by `Common.Codeword.codeCount_eq_digit`).
-/

open Finset

namespace LeanXmss.Codeword

open HashSig Common.Codeword

theorem weight_eq : (∑ d : WinternitzDigit, base ^ d.val) = (base ^ 4 - 1) / (base - 1) := by decide

/-- `[z^147](1 + z + z^2 + z^3)^72`. -/
theorem codeCount_target :
    codeCount chainLength chainCount targetSum = 171599407929672932648141304823101934536 := by
  rw [codeCount_eq_digit (by decide) _ (by decide), weight_eq]
  decide

end LeanXmss.Codeword
