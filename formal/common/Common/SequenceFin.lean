module

public import Statement.LeanSphincs
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The schemes' list forms in the proofs' forms

The statement's `sequenceFin` reads its result at an index directly, for compiled speed; the proofs
take it, and their own copies of it, in the form `Fin.cases head tail`. The statement sums over
`Fin n` as lists, in Lean core (`HashSig.digitSum`, `Sphincs.digestValue`); the proofs as
Mathlib's `∑` (`digitSum_eq_sum`, `digestValue_eq_sum`).
-/

namespace Common

/-- `sequenceFin`'s result is `Fin.cases` of the first result and the rest's. -/
public theorem sequenceFin_succ {m : Type → Type} [Monad m] {α : Type} {n : ℕ}
    (c : Fin (n + 1) → m α) :
    HashSig.OverPermutation.sequenceFin c = do
      let head ← c 0
      let tail ← HashSig.OverPermutation.sequenceFin fun index : Fin n => c index.succ
      return Fin.cases head tail := by
  simp only [HashSig.OverPermutation.sequenceFin]
  congr 1; funext head; congr 1; funext tail; congr 1; funext i
  induction i using Fin.cases <;> simp

/-- A word's digit sum is Mathlib's sum of its digits. -/
public theorem digitSum_eq_sum {n : ℕ} (word : Fin n → HashSig.WinternitzDigit) :
    HashSig.digitSum word = ∑ i, (word i).val := by
  rw [HashSig.digitSum, List.sum_ofFn]

/-- leanSPHINCS's digest calls as one number, Mathlib's sum over the calls. -/
public theorem digestValue_eq_sum (outputs : Sphincs.DigestCall → HashSig.HashOutput) :
    Sphincs.digestValue outputs = ∑ call, (outputs call).toNat * 2 ^ (256 * call.val) := by
  rw [Sphincs.digestValue, List.sum_ofFn]

end Common
