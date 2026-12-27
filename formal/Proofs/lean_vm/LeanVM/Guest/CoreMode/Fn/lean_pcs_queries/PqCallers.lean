/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.PqCallers

  The leanPCS paths' callers (`PqCallers`), read off the registry.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_queries.PqQ
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Tabs
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Sound

/-!
# The leanPCS paths' callers

The registry's callers' table (`Res.glCallers`) lists each loop under its specialisation of
`lean_pcs_queries` and each `lean_pcs_path` under the two loops of its window count (`pq_callers`).
So the level at `lean_pcs_queries`' instances, the shape record's (`pqPre_all`), gives the level at
every honest instance (`pqQ_honest`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.B1.LeanPcs

public section

/-- **The leanPCS paths' callers**, by the kernel over the registry's table. -/
theorem pq_callers : PqCallers := by
  unfold PqCallers
  decide +kernel

/-- **The level at every honest instance, as one statement**, from the level at `lean_pcs_queries`'
instances. -/
theorem pqQAll
    (hpre : ∀ {r : PRef}, r.Ok → ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, PqPre r J) :
    PqQAll :=
  pqQAll_of pq_callers hpre

/-- **The level at every honest instance** of `lean_pcs_queries`, of its loop and of `lean_pcs_path`. -/
theorem pqQ_honest : PqQAll := pqQAll fun hr ↦ pqPre_all CoreMode.Own.lean_pcs_shape.shapeSound tabsAll hr

end

end LeanVM.Guest.EndExec
