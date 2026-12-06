module

public import Statement.LeanSphincsScheme
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The schemes' sums as `Finset` sums

The statement sums a word's digits (`HashSig.digitSum`) and leanSPHINCS's two digest calls
(`Sphincs.digestValue`) as `List.sum` of `List.ofFn`, so that the schemes import no Mathlib.
The proofs read them as sums over `Fin n`.
-/

namespace HashSig

/-- A word's digit sum is the `Finset` sum of its digits. -/
public theorem digitSum_eq_sum {n : Nat} (word : Fin n → WinternitzDigit) :
    digitSum word = ∑ i, (word i).val := by
  rw [digitSum, List.sum_ofFn]

end HashSig

namespace Sphincs

/-- `D_0 ‖ D_1` is the `Finset` sum of the calls' outputs, each at its place. -/
public theorem digestValue_eq_sum (outputs : DigestCall → HashSig.HashOutput) :
    digestValue outputs = ∑ call : DigestCall, (outputs call).toNat * 2 ^ (256 * call.val) := by
  rw [digestValue, List.sum_ofFn]

end Sphincs
