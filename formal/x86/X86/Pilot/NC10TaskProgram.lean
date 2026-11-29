module

public import X86.Pilot.SweepGProgram
public import X86.Pilot.NC10Task
public import X86.Code.F.New_call_10

/-!
# `FillCtx::fill`'s pool task in the program

`New_call_10` by `NC10Task.spec`: `from_elem` discharged by `fromElemF64`, libc's allocator succeeding; one stage of
the stage loop (`StageOk`) and the stack's alignment from its precondition `BP` remain.
-/

namespace X86.Pilot

@[expose] public section

/-- The pool task of `stable_lean_vm_core::tables::FillCtx::fill`: its contract at its address in the program, given
one turn of its stage loop (`NC10Model.StageOk`, with `BP` its precondition, which fixes the stack's alignment),
`from_elem`'s contract discharged, libc's allocator succeeding. -/
theorem fillTask [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hrl : Spec (Labels.label "realloc") Alloc.ReallocPre (MallocKit.NonNull Alloc.ReallocPost))
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {cv : NC10Model.Cv}
    {BP : MachineData → Prop} (hal : ∀ m, BP m → (rspOf m).toNat % 16 = 8)
    (hst : NC10Model.StageOk X86.Code.F.New_call_10.offset cv BP) :
    Spec (Host.addrOf X86.Code.F.New_call_10.offset) (fun m => NC10Model.Pre m ∧ BP m) (NC10Model.Post cv) :=
  NC10Task.spec (X86.Code.F.New_call_10.placed h)
    (Spec.at_entry (X86.Code.F.From_elem_3.placed h) X86.Code.F.From_elem_3.entry_at
      (fromElemF64 h hmal hpm hrl hfree)) hfree hal hst

end

end X86.Pilot
