module

public import X86.Pilot.SweepHint7Program
public import X86.Pilot.SweepHint3Program
public import X86.Pilot.AHxWh
public import X86.Code.F.Execute_apply_hint_73260f48
public import X86.Code.F.Execute_log_at_8d4fe02a
public import X86.Code.F.Execute_fault_890cbd70
public import X86.Code.F.Execute_put_witness_80a08d3f

/-!
# Sweep Hint 10 in the program

`applyHintWitHeap`: `apply_hint`'s arm 7 (`WitnessHeap`) by `AHxWh.body`, `log_at` (with its result slot kept,
`execLogAtM`) and `fault` discharged by their program theorems. `put_witness` is the hypothesis `hExecPutWitness`, not
proved here: `AutoPutWitnessProgram.execPutWitness` proves it of the present code, and its `applyHintWitHeapP` is this
theorem with it discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 7 (`WitnessHeap`): its body at its address in the program. -/
theorem applyHintWitHeap [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc)
    (hExecPutWitness : ∀ (_ : Alloc.Libc), Spec (Host.addrOf X86.Code.F.Execute_put_witness_80a08d3f.offset) PWit.Pre PWit.Post) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 7 AHxWh.BP AHxWh.Q :=
  AHxWh.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_log_at_8d4fe02a.placed h) X86.Code.F.Execute_log_at_8d4fe02a.entry_at (execLogAtM h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_put_witness_80a08d3f.placed h) X86.Code.F.Execute_put_witness_80a08d3f.entry_at
      (hExecPutWitness hlibc))

end

end X86.Pilot
