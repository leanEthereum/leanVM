module

public import Statement.HashSignatures
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# `sequenceFin`

The statement's `sequenceFin` reads its result at an index directly, for compiled speed; the proofs
take it, and their own copies of it, in the form `Fin.cases head tail` (`sequenceFin_succ`). The
statement sums over `Fin n` as lists (`HashSig.digitSum`, `Sphincs.digestValue`), the proofs with
Mathlib's `∑` (`digitSum_eq_sum`, `digestValue_eq_sum`). The lazy random oracle's tables of fresh
queries are in `Common.FreshTable`.
-/

open HashSig.OverPermutation

namespace Common

/-- `sequenceFin`'s result is `Fin.cases` of the first result and the rest's. -/
theorem sequenceFin_succ {m : Type → Type} [Monad m] {α : Type} {n : ℕ}
    (c : Fin (n + 1) → m α) :
    HashSig.OverPermutation.sequenceFin c = do
      let head ← c 0
      let tail ← HashSig.OverPermutation.sequenceFin fun index : Fin n => c index.succ
      return Fin.cases head tail := by
  simp only [HashSig.OverPermutation.sequenceFin]
  congr 1; funext head; congr 1; funext tail; congr 1; funext i
  induction i using Fin.cases <;> simp

theorem bind_id {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x := rfl
theorem pure_id {α : Type} (x : α) : (pure x : Id α) = x := rfl

theorem sequence_id {α : Type} {n : Nat} (f : Fin n → Id α) :
    sequenceFin f = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simp only [sequenceFin, bind_id, pure_id, ih]
      rfl

/-- A value and a tuple of `count` values are a tuple of `count + 1` values. -/
def finHeadTailEquiv (α : Type) (count : Nat) : (α × (Fin count → α)) ≃ (Fin (count + 1) → α) where
  toFun pair := Fin.cases pair.1 pair.2
  invFun values := (values 0, fun index => values index.succ)
  left_inv pair := by
    apply Prod.ext
    · simp
    · funext index
      simp
  right_inv values := by
    funext index
    cases index using Fin.cases <;> simp

/-- A word's digit sum is Mathlib's sum of its digits. -/
theorem digitSum_eq_sum {n : ℕ} (word : Fin n → HashSig.WinternitzDigit) :
    HashSig.digitSum word = ∑ i, (word i).val := by
  rw [HashSig.digitSum, List.sum_ofFn]

end Common
