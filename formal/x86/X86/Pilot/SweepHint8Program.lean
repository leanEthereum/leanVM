module

public import X86.Pilot.SweepHint7Program
public import X86.Pilot.AHxLimb
public import X86.Code.F.Execute_apply_hint_73260f48
public import X86.Code.F.Execute_word_at_435558bc
public import X86.Code.F.Execute_fault_890cbd70

/-!
# Sweep Hint 8 in the program

`applyHintLimbs`: `apply_hint`'s arm 13 (`FieldLimbs`) by `AHxLimb.body`, `word_at`, `fault` and `Mem::put`
discharged.
-/

namespace X86.Pilot

open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- `apply_hint`'s arm 13 (`FieldLimbs`): its body at its address in the program. -/
theorem applyHintLimbs [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 13 AHxLimb.BP AHxLimb.Q :=
  AHxLimb.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at_435558bc.placed h) X86.Code.F.Execute_word_at_435558bc.entry_at (wordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))
    (putSpec h hlibc)

end

end X86.Pilot
