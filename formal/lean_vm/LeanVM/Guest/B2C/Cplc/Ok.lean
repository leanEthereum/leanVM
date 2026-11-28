/-
  LeanVM.Guest.B2C.Cplc.Ok

  A function the local completeness checks accept is complete.
-/

module

public import LeanVM.Guest.B2C.Cplc.SkelSites
public import LeanVM.Guest.B2C.CplOk

/-!
# From the checks to `CplOk`

`cplOk_of`: a function whose certificate passes the local checks (`CplcOk`, which the generated
glue assembles from its pack's theorems) runs (`cplRun_of`), returns only at its end (`lastOkC_of`)
and has its call sites apart (`sitesApart_of`).
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Guest LeanVM.Guest.Memory

@[expose] public section

/-- **A function the local completeness checks accept is complete.** -/
theorem cplOk_of {X : SX} {f : CompiledFunction} {j : ℕ} (h : CplcOk X f j) : B2C.CplOk j :=
  ⟨cplRun_of h, lastOkC_of h.last, fun _ _ _ hw ↦ sitesApart_of h hw⟩

end
end LeanVM.Guest.B2C.Cplc
