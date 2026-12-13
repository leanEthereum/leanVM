/-
  Guest.ChildShape

  A child's announced stack log and rate: which of the guest's opening arms its `verify_sub`
  dispatches to, the parameter a child's share of the budget depends on.
-/

module

public import Guest.Statement.LeanVmGuest
public import Guest.Facts.Guest
public import Zkvm.Verifier

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Node Common.Parameters

@[expose] public section

theorem childShape_of {bytecode : List K} {c : Child} {layout : Layout} {r : ℕ}
    (h : announcedLayoutAndRate bytecode c.proof = some (layout, r)) :
    childShape bytecode c = (layout.stackLog, r) := by
  unfold childShape; rw [h]

end
end LeanVM.Guest
