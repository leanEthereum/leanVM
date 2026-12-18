/-
  LeanVM.Guest.CoreMode.HeapView

  A caller's view of a callee's heap signature: its runs exempt by the semantic contracts left
  out of its preconditions and added to its guarantees.
-/

module

public import LeanVM.Guest.CoreMode.Defs

/-!
# A caller's view of a heap signature

A function with a semantic contract (`CoreMode/Core.lean`'s `SemC`) may have runs of its heap
signature's preconditions its contract writes at its entry (`xpre`), which its callers do not
establish, and runs its contract writes at its return (`xpost`), which its callers may read. A
caller's heap check reads the callee's view `viewS sig xpre xpost`: `HeapModed.viewOf`, the
certificates' data (`CoreMode/Gen/<pack>/DataC.lean`).
-/

namespace LeanVM.Guest.HeapModed

open LeanVM.Guest.CoreMode

@[expose] public section

/-- **A caller's view of a signature**: its preconditions' runs but `xpre`, its guarantees' runs and `xpost`. -/
def viewS (s : HSig) (xpre xpost : List CRun) : HSig :=
  { s with preR := s.preR.filter fun q ↦ !xpre.contains q, postR := s.postR ++ xpost }

theorem viewS_nil (s : HSig) : viewS s [] [] = s := by
  cases s
  simp [viewS]

end

end LeanVM.Guest.HeapModed
