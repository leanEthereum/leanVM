module

public import X86.Pilot.SweepHint7Program
public import X86.Pilot.SweepHint3Program
public import X86.Pilot.AHxWh
public import X86.Code.F.Execute_apply_hint
public import X86.Code.F.Execute_log_at
public import X86.Code.F.Execute_fault
public import X86.Code.F.Execute_put_witness

/-!
# Sweep Hint 10 in the program

`applyHintWitHeap`: `apply_hint`'s arm 7 (`WitnessHeap`) by `AHxWh.body`, `log_at` (with its result slot kept,
`execLogAtM`), `fault` and `put_witness` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 7 (`WitnessHeap`): its body at its address in the program. -/
theorem applyHintWitHeap [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 7 AHxWh.BP AHxWh.Q :=
  AHxWh.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_log_at.placed h) X86.Code.F.Execute_log_at.entry_at (execLogAtM h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_put_witness.placed h) X86.Code.F.Execute_put_witness.entry_at
      (execPutWitness h hlibc))

end

end X86.Pilot
