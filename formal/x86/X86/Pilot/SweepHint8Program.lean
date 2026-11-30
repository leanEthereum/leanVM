module

public import X86.Pilot.SweepHint7Program
public import X86.Pilot.AHxLimb
public import X86.Code.F.Execute_apply_hint
public import X86.Code.F.Execute_word_at
public import X86.Code.F.Execute_fault

/-!
# Sweep Hint 8 in the program

`applyHintLimbs`: `apply_hint`'s arm 13 (`FieldLimbs`) by `AHxLimb.body`, `word_at`, `fault` and `Mem::put`
discharged.
-/

namespace X86.Pilot

open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- `apply_hint`'s arm 13 (`FieldLimbs`): its body at its address in the program. -/
theorem applyHintLimbs [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 13 AHxLimb.BP AHxLimb.Q :=
  AHxLimb.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at.placed h) X86.Code.F.Execute_word_at.entry_at (wordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))
    (putSpec h hlibc)

end

end X86.Pilot
