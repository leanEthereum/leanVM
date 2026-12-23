/-
  LeanVM.Guest.CoreMode.Fn.verify_tables.ExpQv

  `verify_tables`' precondition (`B1.Tables.TablesPre`) at its honest instances (`VtPQAll`), which its caller
  `verify_sub` establishes before the call.
-/

module

public import LeanVM.Guest.CoreMode.Fn.verify_tables.ResVt

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1

@[expose] public section

/-- **`verify_tables`' precondition** at an instance, on the table reader. -/
def VtPQ (r : PRef) (J : Inst) : Prop :=
  ∀ σ bufs kids, J.t = .node fn_idx% «verify_tables» σ bufs kids →
    ∃ pi logMem slotPoint point values, Tables.TablesPre pi logMem slotPoint point values r.img.read
      ((List.range 16).map fun k ↦ σ (.n k))

/-- **`VtPQ` at every honest instance**, of every reference that holds. -/
def VtPQAll : Prop :=
  ∀ r : PRef, r.Ok → ∀ J ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, VtPQ r J

end

end LeanVM.Guest.EndExec
