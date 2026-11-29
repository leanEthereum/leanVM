module

public import X86.Pilot.Program
public import X86.Pilot.ExecClosure2
public import X86.Pilot.ExecClosure5
public import X86.Code.F.Execute_scalars_closure_2
public import X86.Code.F.Execute_scalars_closure_5

/-!
# Sweep E in the program

`execute_scalars`' error closures (`Execute_scalars_closure_2`, `Execute_scalars_closure_5`) by `ExecClosure2.spec`
and `ExecClosure5.spec`, `ExecError::new`'s contract from allocators that succeed discharged, `free`'s assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- `execute_scalars::{closure#2}` (`|f| fail(0, *f)`): its contract at its address in the program, libc's allocator
succeeding. -/
theorem execClosure2 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Execute_scalars_closure_2.offset) (fun m => ExecClosure.Pre 0 (reg m .rdx) m)
      (fun m m' => ExecClosure.Post 0 (reg m .rdx) m m') :=
  ExecClosure2.spec (X86.Code.F.Execute_scalars_closure_2.placed h)
    (Spec.at_entry (X86.Code.F.New_2.placed h) X86.Code.F.New_2.entry_at (execErrorNew h hmal hpm)) hfree

/-- `execute_scalars::{closure#5}` (`|fault| fail(pc, *fault)`): its contract at its address in the program, libc's
allocator succeeding. -/
theorem execClosure5 [Host] [AllocModel] (h : Host.prog = X86.Code.prog)
    (hmal : Spec (Labels.label "malloc") Alloc.MallocPre (MallocKit.NonNull Alloc.MallocPost))
    (hpm : Spec (Labels.label "posix_memalign") Alloc.PosixMemalignPre RustAllocNN.PmOk)
    (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) :
    Spec (Host.addrOf X86.Code.F.Execute_scalars_closure_5.offset)
      (fun m => ExecClosure.Pre (reg m .rdx) (reg m .rcx) m)
      (fun m m' => ExecClosure.Post (reg m .rdx) (reg m .rcx) m m') :=
  ExecClosure5.spec (X86.Code.F.Execute_scalars_closure_5.placed h)
    (Spec.at_entry (X86.Code.F.New_2.placed h) X86.Code.F.New_2.entry_at (execErrorNew h hmal hpm)) hfree

end

end X86.Pilot
