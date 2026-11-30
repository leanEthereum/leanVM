module

public import X86.Pilot.SweepHintProgram
public import X86.Pilot.SweepLBProgram
public import X86.Pilot.ExecLogAt
public import X86.Code.F.Execute_log_at

/-!
# `cpu::execute::apply_hint`'s dispatch and `log_at` in the program

The dispatch at `apply_hint`'s address, each arm's body a hypothesis under its own precondition; `log_at` by
`ExecLogAt.spec`, `k_word_at`, `GPow::log_below` and `fault` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::apply_hint`: the dispatch at its address in the program, arm `t`'s body a hypothesis under its own
precondition `BP t`, required at the hint's tag only. -/
theorem applyHint [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) {BP : Nat → MachineData → Prop}
    {Q : Nat → MachineData → MachineData → Prop}
    (hb : ∀ t < 16, ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset t (BP t) (Q t)) :
    Spec (Host.addrOf X86.Code.F.Execute_apply_hint.offset)
      (fun m => ApplyHint.Pre m ∧ BP (ApplyHint.tagOf m) m) (fun m m' => Q (ApplyHint.tagOf m) m m') :=
  ApplyHint.dispatch (X86.Code.F.Execute_apply_hint.placed h) hb

/-- `cpu::execute::log_at`, the exponent of a cell's g-power or a boxed fault: its contract at its address in the
program. -/
theorem execLogAt [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_log_at.offset) ExecLogAt.Pre ExecLogAt.Post :=
  ExecLogAt.spec (X86.Code.F.Execute_log_at.placed h)
    (Spec.at_entry (X86.Code.F.Execute_k_word_at.placed h) X86.Code.F.Execute_k_word_at.entry_at (kWordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Log_below.placed h) X86.Code.F.Log_below.entry_at (gpowLogBelow h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))

end

end X86.Pilot

