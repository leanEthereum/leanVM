module

public import X86.Pilot.SweepHint9Program
public import X86.Pilot.AHxWe
public import X86.Pilot.AHxDg
public import X86.Pilot.SweepHintProgram
public import X86.Pilot.Program
public import X86.Code.F.Execute_apply_hint_73260f48
public import X86.Code.F.Execute_word_at_435558bc
public import X86.Code.F.Execute_bits_base_be8da4c4
public import X86.Code.F.Field_g_pow_4c6df8db
public import X86.Code.F.Execute_dlog_at_8e8a41e6

/-!
# Sweep Hint 11 in the program

`applyHintWindows`: `apply_hint`'s arm 12 (`WindowsExp`, stack and heap destinations) by `AHxWe.body`, `word_at`,
`bits_base`, `g_pow` and `Mem::put` discharged. `applyHintDigits`: arm 11 (`DigitDecomposeExp`, both destinations) by
`AHxDg.body`, `dlog_at`, `bits_base`, `g_pow` and `Mem::put` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 12 (`WindowsExp`): its body at its address in the program. -/
theorem applyHintWindows [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 12 AHxWe.BP AHxWe.Q :=
  AHxWe.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at_435558bc.placed h) X86.Code.F.Execute_word_at_435558bc.entry_at (wordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_bits_base_be8da4c4.placed h) X86.Code.F.Execute_bits_base_be8da4c4.entry_at
      (execBitsBase h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))
    (putSpec h hlibc)

/-- `apply_hint`'s arm 11 (`DigitDecomposeExp`): its body at its address in the program. -/
theorem applyHintDigits [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 11 AHxDg.BP AHxDg.Q :=
  AHxDg.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_dlog_at_8e8a41e6.placed h) X86.Code.F.Execute_dlog_at_8e8a41e6.entry_at (execDlogAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_bits_base_be8da4c4.placed h) X86.Code.F.Execute_bits_base_be8da4c4.entry_at
      (execBitsBase h hlibc))
    (Spec.at_entry (X86.Code.F.Field_g_pow_4c6df8db.placed h) X86.Code.F.Field_g_pow_4c6df8db.entry_at (fieldGPow h))
    (putSpec h hlibc)

end

end X86.Pilot
