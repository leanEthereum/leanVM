/-
  LeanVM.Guest.Budget.BoundedWalk

  Placed completeness within a bound of a function with `HeapBuf`s and callees, from a valuation
  its body holds on and the path that valuation walks.
-/

module

public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.Ref.Link
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Core.Memory.Retemp

/-!
# Bounded placed completeness along a path

`completeAtDTB_of_relIn` places a pure function. A function that allocates `HeapBuf`s writes
cells the memory must hold before its tree exists, so its completeness names them: `own fp`, the
cells of its buffers when its frame is at `fp`.

-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The events of `fn`'s body at `σ` when it returns, none otherwise. -/
noncomputable def retEvs (fn : Fn) (σ : Val) : List Ev :=
  match walk σ fn.body with
  | .ret es _ => es
  | _ => []

theorem retEvs_of_walk {fn : Fn} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ fn.body = .ret es vs) : retEvs fn σ = es := by
  rw [retEvs, hw]

end
end LeanVM.Guest.B1
