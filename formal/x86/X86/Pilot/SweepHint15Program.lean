module

public import X86.Pilot.SweepHint13Program
public import X86.Pilot.SweepHint3Program
public import X86.Pilot.SweepLBProgram
public import X86.Pilot.AHxAd
public import X86.Pilot.AHxAaT
public import X86.Pilot.AHxAfT
public import X86.Code.F.Execute_k_word_at_8244f796
public import X86.Code.F.Log_below_bcb8c248

/-!
# Sweep Hint 15 in the program

`applyHintAllocDyn`: `apply_hint`'s arm 3 (`AllocDyn`) by `AHxAd.body`, `log_at` (`execLogAtM`) and `alloc`
discharged. `applyHintAllocArm`, `applyHintAllocFrames`: arms 4 (`AllocArm`) and 1 (`AllocFrames`) by `AHxAa.body`,
`AHxAf.body`, `k_word_at`, `GPow::log_below`, `fault` and `alloc` discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- `apply_hint`'s arm 3 (`AllocDyn`): its body at its address in the program. -/
theorem applyHintAllocDyn [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 3 AHxAd.BP AHxAd.Q :=
  AHxAd.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_log_at_8d4fe02a.placed h) X86.Code.F.Execute_log_at_8d4fe02a.entry_at (execLogAtM h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_alloc_be46df7b.placed h) X86.Code.F.Execute_alloc_be46df7b.entry_at (execAlloc h hlibc))

/-- `apply_hint`'s arm 4 (`AllocArm`): its body at its address in the program. -/
theorem applyHintAllocArm [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 4 AHxAa.BP AHxAa.Q :=
  AHxAa.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_k_word_at_8244f796.placed h) X86.Code.F.Execute_k_word_at_8244f796.entry_at (kWordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Log_below_bcb8c248.placed h) X86.Code.F.Log_below_bcb8c248.entry_at (gpowLogBelow h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_alloc_be46df7b.placed h) X86.Code.F.Execute_alloc_be46df7b.entry_at (execAlloc h hlibc))

/-- `apply_hint`'s arm 1 (`AllocFrames`): its body at its address in the program. -/
theorem applyHintAllocFrames [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 1 AHxAf.BP AHxAf.Q :=
  AHxAf.body (X86.Code.F.Execute_apply_hint_73260f48.placed h)
    (Spec.at_entry (X86.Code.F.Execute_k_word_at_8244f796.placed h) X86.Code.F.Execute_k_word_at_8244f796.entry_at (kWordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Log_below_bcb8c248.placed h) X86.Code.F.Log_below_bcb8c248.entry_at (gpowLogBelow h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault_890cbd70.placed h) X86.Code.F.Execute_fault_890cbd70.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_alloc_be46df7b.placed h) X86.Code.F.Execute_alloc_be46df7b.entry_at (execAlloc h hlibc))

end

end X86.Pilot
