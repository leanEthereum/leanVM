module

public import X86.Pilot.SweepHint6Program
public import X86.Pilot.PWit
public import X86.Code.F.Execute_put_witness
public import X86.Pilot.AHxWit
public import X86.Code.F.Execute_apply_hint
public import X86.Code.F.Execute_fault

/-!
# Sweep Hint 7 in the program

`execPutWitness`: `cpu::execute::put_witness` by `PWit.spec`, `Mem::put` discharged. `applyHintWit`: `apply_hint`'s
arm 6 (`WitnessStack`) by `AHxWit.body`, `fault` and `put_witness` discharged.
-/

namespace X86.Pilot

open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- **`cpu::execute::put_witness`**: its contract at its address in the program. -/
theorem execPutWitness [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_put_witness.offset) PWit.Pre PWit.Post :=
  PWit.spec (X86.Code.F.Execute_put_witness.placed h) (putSpec h hlibc)

/-- `apply_hint`'s arm 6 (`WitnessStack`): its body at its address in the program. -/
theorem applyHintWit [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 6 AHxWit.BP AHxWit.Q :=
  AHxWit.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_put_witness.placed h) X86.Code.F.Execute_put_witness.entry_at
      (execPutWitness h hlibc))

end

end X86.Pilot
