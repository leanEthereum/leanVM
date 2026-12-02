/-
  LeanVM.Facts.Library

  The statement's small library definitions are Mathlib's.
-/

module

public import Statement.LeanVmGuest
public import Statement.LeanSphincs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Perm.Subperm

/-!
# The statement's library definitions are Mathlib's

The statement imports no library, so it states a few of Mathlib's definitions itself; each is
Mathlib's: `quad` is `![a, b, c, d]` (`quad_eq_vecCons`), `IsSubMultiset` is `List.Subperm`
(`isSubMultiset_iff_subperm`), and the sums over `List.ofFn` are `Finset` sums
(`digitSum_eq_sum`, `digestValue_eq_sum`). The others are proved where they are used:
`CostMachine.update` is `Function.update` (`CostMachine.update_eq_update`), `log2Ceil` is
`Nat.clog 2` (`Protocol.Verifier.log2Ceil_eq_clog`), and the fields are CompPoly's
(`Common.FieldBridge`).
-/

@[expose] public section

namespace LeanVM.Semantics

theorem quad_eq_vecCons {α : Type} (a b c d : α) : quad a b c d = ![a, b, c, d] := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

end LeanVM.Semantics

namespace LeanVM.Node

theorem isSubMultiset_iff_subperm {α : Type} (l₁ l₂ : List α) :
    IsSubMultiset l₁ l₂ ↔ l₁.Subperm l₂ := Iff.rfl

end LeanVM.Node

theorem HashSig.digitSum_eq_sum {n : Nat} (word : Fin n → HashSig.WinternitzDigit) :
    HashSig.digitSum word = ∑ i, (word i).val := by
  rw [HashSig.digitSum, List.sum_ofFn]

theorem Sphincs.digestValue_eq_sum (outputs : Sphincs.DigestCall → HashSig.HashOutput) :
    Sphincs.digestValue outputs = ∑ call, (outputs call).toNat * 2 ^ (256 * call.val) := by
  rw [Sphincs.digestValue, List.sum_ofFn]

end
