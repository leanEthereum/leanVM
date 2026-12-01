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

`applyHintWit`: `apply_hint`'s arm 6 (`WitnessStack`) by `AHxWit.body`, `fault` discharged by its program theorem.
`put_witness` is the hypothesis `hExecPutWitness`, not proved here: `AutoPutWitnessProgram.execPutWitness` proves it of
the present code, and its `applyHintWitP` is this theorem with it discharged.
-/

namespace X86.Pilot

open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- `apply_hint`'s arm 6 (`WitnessStack`): its body at its address in the program. -/
theorem applyHintWit [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hExecPutWitness : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Execute_put_witness_80a08d3f.offset) PWit.Pre PWit.Post) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 6 AHxWit.BP AHxWit.Q :=
  AHxWit.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_put_witness_80a08d3f.placed h) X86.Code.F.Execute_put_witness_80a08d3f.entry_at
      (hExecPutWitness hlibc))

end

end X86.Pilot
