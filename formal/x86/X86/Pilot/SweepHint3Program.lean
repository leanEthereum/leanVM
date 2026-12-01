module

public import X86.Pilot.SweepHint2Program
public import X86.Pilot.BitsBase
public import X86.Pilot.BitsBaseLogM2
public import X86.Code.F.Execute_bits_base_be8da4c4

/-!
# `cpu::execute::bits_base` in the program

`log_at` with its result slot kept (`ExecLogAt.specM`), and `bits_base` by `BitsBase.spec` over it and `fault`.
-/

namespace X86.Pilot

@[expose] public section

/-- `cpu::execute::log_at`, its result slot still data memory: its contract at its address in the program. -/
theorem execLogAtM [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_log_at_8d4fe02a.offset) ExecLogAt.Pre ExecLogAt.PostM :=
  ExecLogAt.specM (X86.Code.F.Execute_log_at_8d4fe02a.placed h)
    (Spec.at_entry (X86.Code.F.Execute_k_word_at_8244f796.placed h) X86.Code.F.Execute_k_word_at_8244f796.entry_at (kWordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Log_below_bcb8c248.placed h) X86.Code.F.Log_below_bcb8c248.entry_at (gpowLogBelow h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

/-- `cpu::execute::bits_base`, where a computed-advice bit buffer starts: its contract at its address in the
program. -/
theorem execBitsBase [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_bits_base_be8da4c4.offset) BitsBase.Pre BitsBase.Post :=
  BitsBase.spec (X86.Code.F.Execute_bits_base_be8da4c4.placed h)
    (Spec.at_entry (X86.Code.F.Execute_log_at_8d4fe02a.placed h) X86.Code.F.Execute_log_at_8d4fe02a.entry_at (execLogAtM h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

end

end X86.Pilot
