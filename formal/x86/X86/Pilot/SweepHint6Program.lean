module

public import X86.Pilot.SweepHint5Program
public import X86.Pilot.PBits
public import X86.Code.F.Execute_put_bits
public import X86.Pilot.AHxInv
public import X86.Pilot.Program
public import X86.Code.F.Execute_apply_hint
public import X86.Code.F.Execute_word_at
public import X86.Code.F.Execute_fault
public import X86.Code.F.Inv_2

/-!
# Sweep Hint 6 in the program

`putSpec`: `ExecScalarsMemSpec.PutSpec` from `memPut`, its precondition's alignment and header apartness from
`MemCallAt`. `execPutBits`: `cpu::execute::put_bits` by `PBits.spec`, `Mem::put` discharged. `applyHintInv`:
`apply_hint`'s arm 14 (`Inverse`) by `AHxInv.body`, `word_at`, `fault`, `F128::inv` and `Mem::put` discharged.
-/

namespace X86.Pilot

open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- **`ExecScalarsMemSpec.PutSpec`**: `Mem::put`'s contract at its label. -/
theorem putSpec [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) : PutSpec :=
  putSpec_of h hlibc (fun _ hm => hm.1.al) (fun _ hm => hm.1.hdr)

/-- **`cpu::execute::put_bits`**: its contract at its address in the program. -/
theorem execPutBits [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_put_bits.offset) PBits.Pre PBits.Post :=
  PBits.spec (X86.Code.F.Execute_put_bits.placed h) (putSpec h hlibc)

/-- `apply_hint`'s arm 14 (`Inverse`): its body at its address in the program. -/
theorem applyHintInv [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint.offset 14 AHxInv.BP AHxInv.Q :=
  AHxInv.body (X86.Code.F.Execute_apply_hint.placed h)
    (Spec.at_entry (X86.Code.F.Execute_word_at.placed h) X86.Code.F.Execute_word_at.entry_at (wordAt h hlibc))
    (Spec.at_entry (X86.Code.F.Execute_fault.placed h) X86.Code.F.Execute_fault.entry_at (execFault h hlibc))
    (Spec.at_entry (X86.Code.F.Inv_2.placed h) X86.Code.F.Inv_2.entry_at (f128Inv h)) (putSpec h hlibc)

end

end X86.Pilot
