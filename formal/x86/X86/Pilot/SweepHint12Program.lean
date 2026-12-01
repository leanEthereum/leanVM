module

public import X86.Pilot.SweepHint11Program
public import X86.Pilot.AHxLc
public import X86.Code.F.Cell_9a8a1c51
public import X86.Code.F.Execute_fault_890cbd70
public import X86.Pilot.AHxCa
public import X86.Pilot.SweepPProgram
public import X86.Code.F.Extend_3632611c

/-!
# Sweep Hint 12 in the program

`applyHintLog2`: `apply_hint`'s arm 8 (`Log2Ceil`, stack and heap destinations) by `AHxLc.body`, `bits_base`,
`Mem::cell`, `g_pow`, `Mem::put` and `fault` discharged. `applyHintCellAddr`: arm 5 (`CellAddress`) by `AHxCa.body`,
`GPow::extend`, `Mem::put` and `fault` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 8 (`Log2Ceil`): its body at its address in the program. -/
theorem applyHintLog2 [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 8 AHxLc.BP AHxLc.Q :=
  AHxLc.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_bits_base_be8da4c4.placed h) X86.Code.F.Execute_bits_base_be8da4c4.entry_at
      (execBitsBase h hlibc))
    (Spec.at_entry (X86.Code.F.Cell_9a8a1c51.placed h) X86.Code.F.Cell_9a8a1c51.entry_at (memCell h))
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))
    (putSpec h hlibc)
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

/-- `apply_hint`'s arm 5 (`CellAddress`): its body at its address in the program. -/
theorem applyHintCellAddr [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 5 AHxCa.BP AHxCa.Q :=
  AHxCa.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Extend_3632611c.placed h) X86.Code.F.Extend_3632611c.entry_at (gpowExtend h hlibc))
    (putSpec h hlibc)
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))

end

end X86.Pilot
