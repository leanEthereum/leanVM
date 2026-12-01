module

public import X86.Pilot.PWA
public import X86.Pilot.SweepHint14Program

/-!
# `cpu::execute::put_witness` in the program

`execPutWitness`: the kept contract `PWit.Pre`/`PWit.Post` at `put_witness`'s address, by `PWit.PWA.spec` with
`Mem::put` discharged (`putSpec`). It is the hypothesis `hExecPutWitness` of `applyHintWit`, `applyHintWitHeap` and
`applyHintArms`; `applyHintWitP`, `applyHintWitHeapP`, `applyHintArmsP` are those theorems with it discharged.
-/

namespace X86.Pilot

@[expose] public section

/-- **`cpu::execute::put_witness`**: its contract at its address in the program. -/
theorem execPutWitness [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_put_witness_80a08d3f.offset) PWit.Pre PWit.Post :=
  PWit.PWA.spec (X86.Code.F.Execute_put_witness_80a08d3f.placed h) (putSpec h hlibc)

/-- `apply_hint`'s arm 6 (`WitnessStack`), `put_witness` discharged. -/
theorem applyHintWitP [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 6 AHxWit.BP AHxWit.Q :=
  applyHintWit h hlibc (execPutWitness h)

/-- `apply_hint`'s arm 7 (`WitnessHeap`), `put_witness` discharged. -/
theorem applyHintWitHeapP [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    ApplyHint.BodyOk X86.Code.F.Execute_apply_hint_73260f48.offset 7 AHxWh.BP AHxWh.Q :=
  applyHintWitHeap h hlibc (execPutWitness h)

/-- **`cpu::execute::apply_hint`** over its arms, `put_witness` discharged. -/
theorem applyHintArmsP [XHostV] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.Execute_apply_hint_73260f48.offset)
      (fun m => ApplyHint.Pre m ∧ AHxAr.hintBP (ApplyHint.tagOf m) m)
      (fun m m' => AHxAr.hintQ (ApplyHint.tagOf m) m m') :=
  applyHintArms h hlibc (execPutWitness h)

end

end X86.Pilot
