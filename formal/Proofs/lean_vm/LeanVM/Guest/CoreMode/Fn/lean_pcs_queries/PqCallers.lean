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

`pq_callers`: the registry's callers' table (`Res.glCallers`, `lean_pcs_queries`' own entries) lists each
loop under its specialisation of `lean_pcs_queries` and each `lean_pcs_path` under the two loops of its window
count. `pqQAll`: the level at every honest instance, from the level at `lean_pcs_queries`' instances
alone. `pqQ_honest`: the level at every honest instance, the level at `lean_pcs_queries`' instances being
the shape record's (`pqPre_all` on `lean_pcs_shape`'s meaning, `Own.lean_pcs_shape.shapeSound`, and the tables
carried from `main`, `tabsAll`).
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
