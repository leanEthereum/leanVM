/-
  LeanVM.Guest.Budget.Weighs

  A tree's weight bound as a property of the tree (`WeighsLe`), and one from a bound on the valid
  trees whose arguments satisfy a precondition: a tree's arguments are its valuation's
  parameters, so every run of it has the arguments of any one.
-/

module

public import LeanVM.Guest.Memory.Size

/-!
# A tree's weight bound

`WeighsLe ω B t`: every valid run of `t` (on any reader, its `HeapBuf`s its paths') weighs at most
`B` at `ω`. `valid_args_eq`: two valid runs of one tree have the same arguments.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **Every valid run of `t` weighs at most `B` at `ω`.** -/
def WeighsLe (P : Core.Program) (ω : FnId → ℕ) (B : ℕ) (t : Tree) : Prop :=
  ∀ (rd : Reader) (args rets : List E), t.Valid P rd args rets → t.BufsOk P → t.weight ω ≤ B

variable {P : Core.Program}

/-- **A tree's arguments are its valuation's parameters**: two valid runs have the same. -/
theorem valid_args_eq {t : Tree} {rd rd' : Reader} {args args' rets rets' : List E}
    (h : t.Valid P rd args rets) (h' : t.Valid P rd' args' rets') : args = args' := by
  cases t with
  | phantom => exact h.elim
  | node f σ bufs kids =>
    obtain ⟨fn, hf, hp, -⟩ := h
    obtain ⟨fn', hf', hp', -⟩ := h'
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    exact hp.symm.trans hp'

end
end LeanVM.Guest.Budget
