module

public import X86.Pilot.Program
public import X86.Pilot.ExecClosure2
public import X86.Pilot.ExecClosure5
public import X86.Code.F.Execute_scalars_closure_2_c02a85e7
public import X86.Code.F.Execute_scalars_closure_5_24b15ee8

/-!
# Sweep E in the program

`execute_scalars`' error closures (`Execute_scalars_closure_2`, `Execute_scalars_closure_5`) by `ExecClosure2.spec`
and `ExecClosure5.spec`, `ExecError::new`'s contract from allocators that succeed discharged, `free`'s assumed.
-/

namespace X86.Pilot

@[expose] public section

/-- `execute_scalars::{closure#2}` (`|f| fail(0, *f)`): its contract at its address in the program, libc's allocator
succeeding. -/
theorem execClosure2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_scalars_closure_2_c02a85e7.offset) (fun m => ExecClosure.Pre 0 (reg m .rdx) m)
      (fun m m' => ExecClosure.Post 0 (reg m .rdx) m m') :=
  ExecClosure2.spec (X86.Code.F.Execute_scalars_closure_2_c02a85e7.placed h)
    (Spec.at_entry (X86.Code.F.New_d537d7ad.placed h) X86.Code.F.New_d537d7ad.entry_at (execErrorNew h hlibc)) hlibc.free

/-- `execute_scalars::{closure#5}` (`|fault| fail(pc, *fault)`): its contract at its address in the program, libc's
allocator succeeding. -/
theorem execClosure5 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_scalars_closure_5_24b15ee8.offset)
      (fun m => ExecClosure.Pre (reg m .rdx) (reg m .rcx) m)
      (fun m m' => ExecClosure.Post (reg m .rdx) (reg m .rcx) m m') :=
  ExecClosure5.spec (X86.Code.F.Execute_scalars_closure_5_24b15ee8.placed h)
    (Spec.at_entry (X86.Code.F.New_d537d7ad.placed h) X86.Code.F.New_d537d7ad.entry_at (execErrorNew h hlibc)) hlibc.free

end

end X86.Pilot
