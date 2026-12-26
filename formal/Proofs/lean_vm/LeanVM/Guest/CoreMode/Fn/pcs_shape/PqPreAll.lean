/-
  LeanVM.Guest.CoreMode.Fn.pcs_shape.PqPreAll

  `PqPre` at every honest instance, with no assumption left.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQDefs
import LeanVM.Guest.CoreMode.Fn.pcs_shape.Tabs
import LeanVM.Guest.CoreMode.Fn.pcs_shape.Sound

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

public section

/-- **The level's count, query records and tables at every honest instance of `pcs_queries`**
(`pqPre_all` on `pcs_shape`'s meaning, `Own.pcs_shape.shapeSound`, and the tables carried from
`main`, `tabsAll`). -/
theorem pqPre_honest {r : PRef} (hr : r.Ok) :
    ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, PqPre r J :=
  pqPre_all CoreMode.Own.pcs_shape.shapeSound tabsAll hr

end

end LeanVM.Guest.EndExec
