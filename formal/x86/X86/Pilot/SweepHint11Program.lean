module

public import X86.Pilot.SweepHint9Program
public import X86.Pilot.AHxWe
public import X86.Pilot.AHxDg
public import X86.Pilot.SweepHintProgram
public import X86.Pilot.Program
public import X86.Code.F.Execute_apply_hint
public import X86.Code.F.Execute_word_at
public import X86.Code.F.Execute_bits_base
public import X86.Code.F.Field_g_pow
public import X86.Code.F.Execute_dlog_at

/-!
# Sweep Hint 11 in the program

`applyHintWindows`: `apply_hint`'s arm 12 (`WindowsExp`, stack and heap destinations) by `AHxWe.body`, `word_at`,
`bits_base`, `g_pow` and `Mem::put` discharged. `applyHintDigits`: arm 11 (`DigitDecomposeExp`, both destinations) by
`AHxDg.body`, `dlog_at`, `bits_base`, `g_pow` and `Mem::put` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 12 (`WindowsExp`): its body at its address in the program. -/
theorem applyHintWindows [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 12 AHxWe.BP AHxWe.Q :=
  AHxWe.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at.placed h) X86.Code.F.Execute_word_at.entry_at (wordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_bits_base.placed h) X86.Code.F.Execute_bits_base.entry_at
      (execBitsBase h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h))
    (putSpec h hlibc)

/-- `apply_hint`'s arm 11 (`DigitDecomposeExp`): its body at its address in the program. -/
theorem applyHintDigits [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 11 AHxDg.BP AHxDg.Q :=
  AHxDg.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_dlog_at.placed h) X86.Code.F.Execute_dlog_at.entry_at (execDlogAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_bits_base.placed h) X86.Code.F.Execute_bits_base.entry_at
      (execBitsBase h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow.placed h) X86.Code.F.Field_g_pow.entry_at (fieldGPow h))
    (putSpec h hlibc)

end

end X86.Pilot
