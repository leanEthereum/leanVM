/-
  LeanVM.Compiler.Kernel.Seq

  A number the kernel evaluates once before a check reads it, equal to the number itself.
-/

module

public import Init.Prelude

/-!
# Numbers evaluated first

The kernel evaluates by substitution: a number handed on unevaluated (a fold over a function's
code) is evaluated again at each read that is not the same term (`Guest/KernelLit.lean`, "Walks and
state"). `natSeqK n k` is `k n` with `n` evaluated first, its literal handed on by the recursor as
`Nat.succ m` (`natSeqK_eq`).
-/

namespace LeanVM.Compiler

universe v

@[expose] public section

/-- `k n`, `n` evaluated first: the recursor hands on its literal as `Nat.succ m`. -/
def natSeqK {β : Sort v} (n : Nat) (k : Nat → β) : β :=
  Nat.rec (motive := fun _ => β) (k 0) (fun m _ => k (Nat.succ m)) n

theorem natSeqK_eq {β : Sort v} (n : Nat) (k : Nat → β) : natSeqK n k = k n := by
  cases n <;> rfl

end
end LeanVM.Compiler
