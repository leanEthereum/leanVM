module

public import X86.Pilot.Program
public import X86.Pilot.ApplyHintArmPrint
public import X86.Pilot.ApplyHintArmFrame
public import X86.Pilot.SweepXProgram
public import X86.Code.F.Execute_apply_hint
public import X86.Pilot.SweepDlogProgram
public import X86.Pilot.ExecDlogAt
public import X86.Code.F.Execute_dlog_at

/-!
# `cpu::execute::apply_hint`'s arms and its executor helpers in the program

Each arm's body (`ApplyHint.BodyOk`) at `apply_hint`'s address, its callees' contracts discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 15 (`Print`): its body at its address in the program, given a `malloc` that succeeds. -/
theorem applyHintPrint [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 15 ApplyHint.Print.BP ApplyHint.Print.Q :=
  ApplyHint.Print.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))

/-- `apply_hint`'s arm 0 (`FrameAddress`): its body at its address in the program, `GPow::note` discharged. -/
theorem applyHintFrame [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 0 ApplyHint.Frame.BP ApplyHint.Frame.Q :=
  ApplyHint.Frame.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Note.placed h) X86.Code.F.Note.entry_at (gpowNote h hlibc))

/-- `cpu::execute::dlog_at`, a cell's discrete log or a boxed fault: its contract at its address in the program. -/
theorem execDlogAt [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_dlog_at.offset) ExecDlogAt.Pre ExecDlogAt.Post :=
  ExecDlogAt.spec (X86.Code.F.Execute_dlog_at.placed h)
    (Spec.at_entry (X86.Code.F.Execute_k_word_at.placed h) X86.Code.F.Execute_k_word_at.entry_at (kWordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Dlog.placed h) X86.Code.F.Dlog.entry_at (SweepDlogProgram.dlog h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))

end

end X86.Pilot
