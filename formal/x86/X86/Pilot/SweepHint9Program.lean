module

public import X86.Pilot.SweepHint8Program
public import X86.Pilot.SweepHint3Program
public import X86.Pilot.AHxBd
public import X86.Pilot.AHxBe
public import X86.Pilot.SweepHintProgram
public import X86.Code.F.Execute_apply_hint
public import X86.Code.F.Execute_word_at
public import X86.Code.F.Execute_bits_base
public import X86.Code.F.Execute_put_bits
public import X86.Code.F.Execute_dlog_at

/-!
# Sweep Hint 9 in the program

`applyHintBits`: `apply_hint`'s arm 9 (`BitDecompose`, stack and heap destinations) by `AHxBd.body`, `word_at`,
`bits_base` and `put_bits` discharged. `applyHintBitsExp`: arm 10 (`BitDecomposeExp`, both destinations) by
`AHxBe.body`, `dlog_at`, `bits_base` and `put_bits` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 9 (`BitDecompose`): its body at its address in the program. -/
theorem applyHintBits [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 9 AHxBd.BP AHxBd.Q :=
  AHxBd.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at.placed h) X86.Code.F.Execute_word_at.entry_at (wordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_bits_base.placed h) X86.Code.F.Execute_bits_base.entry_at
      (execBitsBase h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_put_bits.placed h) X86.Code.F.Execute_put_bits.entry_at (execPutBits h hlibc))

/-- `apply_hint`'s arm 10 (`BitDecomposeExp`): its body at its address in the program. -/
theorem applyHintBitsExp [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 10 AHxBe.BP AHxBe.Q :=
  AHxBe.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_dlog_at.placed h) X86.Code.F.Execute_dlog_at.entry_at (execDlogAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_bits_base.placed h) X86.Code.F.Execute_bits_base.entry_at
      (execBitsBase h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_put_bits.placed h) X86.Code.F.Execute_put_bits.entry_at (execPutBits h hlibc))

end

end X86.Pilot
