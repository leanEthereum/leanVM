/-
  LeanVM.Guest.Memory.PlacedIn

  A tree placed somewhere loading from a region: the placement-free trace of a callee's completeness.
-/

module

public import LeanVM.Core.Memory.Regions

/-!
# Placed somewhere, loading from a region

`Tree.PlacedIn P fs cert R t`: `t` is valid on some reader, within its buffers' sizes, and placed somewhere with
every load in `R` or its data. It does not name the placement, so a caller's predicate of its callees' trees can
carry it.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- **A tree placed somewhere, loading from `R` or its data**, valid on some reader. -/
def _root_.LeanVM.Core.Memory.Tree.PlacedIn (P : Core.Program) (fs : FnId → ℕ) (cert : FnId → V → ℕ) (R : ℕ → Prop) (t : Tree) :
    Prop :=
  ∃ (p : ℕ × ℕ) (rd : Reader) (args rets : List E), t.Valid P rd args rets ∧ t.BufsOk P ∧
    t.Placed P fs cert p ∧ t.LoadsIn P fs cert R p

variable {P : Core.Program}

end

end LeanVM.Guest.Memory
