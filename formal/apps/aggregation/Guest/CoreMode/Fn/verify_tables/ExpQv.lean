/-
  Guest.CoreMode.Fn.verify_tables.ExpQv

  `verify_tables`' precondition (`Functions.Tables.TablesPre`) at its honest instances (`VtPQAll`), which its caller
  `verify_sub` establishes before the call.
-/

module

public import Guest.CoreMode.Fn.verify_tables.ResVt

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Functions

@[expose] public section

/-- **`verify_tables`' precondition** at an instance, on the table reader. -/
def VtPQ (r : Ref) (J : Inst) : Prop :=
  ∀ σ bufs kids, J.t = .node fn_idx% «verify_tables» σ bufs kids →
    ∃ pi logMem weights point values, Tables.TablesPre pi logMem weights point values r.img.read
      ((List.range 18).map fun k ↦ σ (.n k))

/-- **`VtPQ` at every honest instance**, of every reference that holds. -/
def VtPQAll : Prop :=
  ∀ r : Ref, r.Ok → ∀ J ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T, VtPQ r J

end

end LeanVM.Guest.EndExec
