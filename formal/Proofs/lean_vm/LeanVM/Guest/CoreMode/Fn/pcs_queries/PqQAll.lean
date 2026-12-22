/-
  LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQAll

  A leanPCS level at every honest instance of `pcs_queries`, of its loop and of `pcs_path`: the statement the
  functions' own soundness rests on.
-/

module

public import LeanVM.Guest.CoreMode.Fn.pcs_queries.PqQDefs

namespace LeanVM.Guest.EndExec

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- **The level at every honest instance** (`PqQ`), of every reference run. -/
def PqQAll : Prop :=
  ∀ {r : Ref}, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, PqQ r J

end

end LeanVM.Guest.EndExec
