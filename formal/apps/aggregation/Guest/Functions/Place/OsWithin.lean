/-
  Guest.Functions.Place.OsWithin

  An opening arm's node by its callees' words: each entered callee one of its call statement's,
  within its name's bound.
-/

module

public import Guest.Functions.Place.OsBos
public import Guest.CompletenessBounds.FlatShape

/-!
# An arm's callees within their bounds

`OneWithin fs Bnd m names t`: `t` is a call of one of `names` allocating at most `Bnd` of its name,
on arguments the arm `m` passes it (`osArgsOk`). `OsWithin fs Bnd m t`: `t` is a node of the arm `m`
whose `i`-th entered callee is `OneWithin` the callees of the body's `i`-th call statement
(`osCallees`). The budget counts an arm's instructions callee by callee from it (`Count/OsCnt`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions.Whir
open Common.Parameters

@[expose] public section

/-- **A call of one of `names`, within its name's bound**, on arguments the arm `m` passes it. -/
def OneWithin (fs Bnd : FnId → ℕ) (m : ℕ) (names : List FnId) (t : Tree) : Prop :=
  t.name ∈ names ∧ t.total fs ≤ Bnd t.name ∧
    ∀ (rd : Reader) (args rets : List E), t.Valid coreProgram rd args rets → osArgsOk m t.name args

/-- **A node of the arm `m`, its entered callees within their bounds** in call order. -/
def OsWithin (fs Bnd : FnId → ℕ) (m : ℕ) : Tree → Prop :=
  Budget.FlatShape coreProgram (openStackedName m) ((osCallees (osCfg m)).map (OneWithin fs Bnd m))

end
end LeanVM.Guest.Functions
