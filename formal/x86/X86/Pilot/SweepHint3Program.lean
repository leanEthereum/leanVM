module

public import X86.Pilot.SweepHint2Program
public import X86.Pilot.BitsBase
public import X86.Pilot.BitsBaseLogM2
public import X86.Code.F.Execute_bits_base

/-!
# `cpu::execute::bits_base` in the program

`log_at` with its result slot kept (`ExecLogAt.specM`), and `bits_base` by `BitsBase.spec` over it and `fault`.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::log_at`, its result slot still data memory: its contract at its address in the program. -/
theorem execLogAtM [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_log_at.offset) ExecLogAt.Pre ExecLogAt.PostM :=
  ExecLogAt.specM (X86.Code.F.Execute_log_at.placed h)
    (Spec.at_entry (X86.Code.F.Execute_k_word_at.placed h) X86.Code.F.Execute_k_word_at.entry_at (kWordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Log_below.placed h) X86.Code.F.Log_below.entry_at (gpowLogBelow h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))

/-- `cpu::execute::bits_base`, where a computed-advice bit buffer starts: its contract at its address in the
program. -/
theorem execBitsBase [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_bits_base.offset) BitsBase.Pre BitsBase.Post :=
  BitsBase.spec (X86.Code.F.Execute_bits_base.placed h)
    (Spec.at_entry (X86.Code.F.Execute_log_at.placed h) X86.Code.F.Execute_log_at.entry_at (execLogAtM h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))

end

end X86.Pilot
