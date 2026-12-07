/-
  LeanVM.Facts.DigestValue

  leanSPHINCS's digest value is Mathlib's sum over the digest calls.
-/

module

public import Statement.LeanSphincs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace LeanVM

/-- leanSPHINCS's digest calls as one number, Mathlib's sum over the calls. -/
theorem digestValue_eq_sum (outputs : Sphincs.DigestCall → HashSig.HashOutput) :
    Sphincs.digestValue outputs = ∑ call, (outputs call).toNat * 2 ^ (256 * call.val) := by
  rw [Sphincs.digestValue, List.sum_ofFn]

end LeanVM
