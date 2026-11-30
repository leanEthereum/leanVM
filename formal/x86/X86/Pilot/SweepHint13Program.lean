module

public import X86.Pilot.SweepHint12Program
public import X86.Pilot.SweepXProgram
public import X86.Pilot.ExecProgram
public import X86.Pilot.AHxAl
public import X86.Pilot.AHxArA
public import X86.Code.F.Execute_alloc
public import X86.Code.F.Note
public import X86.Code.F.Grow

/-!
# Sweep Hint 13 in the program

`execAlloc`: `cpu::execute::alloc` by `AHxAl.spec`, `fault`, `GPow::extend`, `GPow::note`, `Mem::grow` and `Mem::put`
discharged. `applyHintAlloc`: `apply_hint`'s arm 2 (`Alloc`) by `AHxAr.body2`, `alloc` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- **`cpu::execute::alloc`**: its contract at its address in the program. -/
theorem execAlloc [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_alloc.offset) AHxAl.Pre AHxAl.Post :=
  AHxAl.spec (X86.Code.F.Execute_alloc.placed h)
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Extend_2.placed h) X86.Code.F.Extend_2.entry_at (gpowExtend h hlibc))
    (Spec.at_entry (X86.Code.F.Note.placed h) X86.Code.F.Note.entry_at (gpowNote h hlibc))
    (Spec.at_entry (X86.Code.F.Grow.placed h) X86.Code.F.Grow.entry_at (execGrow h hlibc))
    (putSpec h hlibc)


/-- `apply_hint`'s arm 2 (`Alloc`): its body at its address in the program. -/
theorem applyHintAlloc [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 2 AHxAr.BP2 AHxAr.Q2 :=
  AHxAr.body2 (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_alloc.placed h) X86.Code.F.Execute_alloc.entry_at (execAlloc h hlibc))

end

end X86.Pilot
