/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.PqCallers

  The leanPCS paths' callers (`PqCallers`), read off the registry.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQ
import LeanVM.Guest.CoreMode.Fn.pcs_shape.PqPreAll

/-!
# The leanPCS paths' callers

`pq_callers`: the registry's callers' table (`Res.glCallers`, `pcs_queries`' own entries) lists each
loop under its specialisation of `pcs_queries` and each `pcs_path` under the two loops of its window
count. `pqQAll`: the level at every honest instance, from the level at `pcs_queries`' instances
alone. `pqQ_honest`: the level at every honest instance, the level at `pcs_queries`' instances being
the shape record's (`pqPre_honest`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1.Pcs

public section

/-- **The leanPCS paths' callers**, by the kernel over the registry's table. -/
theorem pq_callers : PqCallers := by
  unfold PqCallers
  decide +kernel

/-- **The level at every honest instance, as one statement**, from the level at `pcs_queries`'
instances. -/
theorem pqQAll
    (hpre : ∀ {r : Ref}, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, PqPre r J) :
    PqQAll :=
  pqQAll_of pq_callers hpre

/-- **The level at every honest instance** of `pcs_queries`, of its loop and of `pcs_path`. -/
theorem pqQ_honest : PqQAll := pqQAll fun hr ↦ pqPre_honest hr

end

end LeanVM.Guest.EndExec
