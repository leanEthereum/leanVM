/-
  LeanVM.Guest.CoreMode.Fam.ResS

  A value nonzero at every honest instance of a function: what a listed divisor (`CoreMode.coreNzs`)
  asks of each function's own proof.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefAll

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **A value nonzero at every honest instance of a function** (B1's). -/
def NzVal (f : String) (v : V) : Prop :=
  ∀ r : Ref, r.Ok → ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ σ bufs kids,
    I.t = .node f σ bufs kids → σ v ≠ 0

end

end LeanVM.Guest.EndExec
