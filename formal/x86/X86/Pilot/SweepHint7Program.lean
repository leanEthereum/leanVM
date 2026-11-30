module

public import X86.Pilot.SweepHint6Program
public import X86.Pilot.PWitPut1
public import X86.Pilot.PWitKit
public import X86.Code.F.Execute_put_witness_80a08d3f
public import X86.Pilot.AHxWit
public import X86.Code.F.Execute_apply_hint_73260f48
public import X86.Code.F.Execute_fault_890cbd70

/-!
# Sweep Hint 7 in the program

`execPutWitness`: `cpu::execute::put_witness` by `PWit.spec`, `Mem::put` discharged. `applyHintWit`: `apply_hint`'s
arm 6 (`WitnessStack`) by `AHxWit.body`, `fault` and `put_witness` discharged.
-/

namespace X86.Pilot

open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- `apply_hint`'s arm 6 (`WitnessStack`): its body at its address in the program. -/
theorem applyHintWit [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hExecPutWitness : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Execute_put_witness_80a08d3f.offset) PWit.Pre PWit.Post) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 6 AHxWit.BP AHxWit.Q :=
  AHxWit.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_put_witness_80a08d3f.placed h) X86.Code.F.Execute_put_witness_80a08d3f.entry_at
      (hExecPutWitness hlibc))

end

end X86.Pilot
