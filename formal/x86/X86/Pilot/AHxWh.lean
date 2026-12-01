module

public import X86.Pilot.AHxWhS365

/-!
# `cpu::execute::apply_hint`, arm 7 (`WitnessHeap`)

`step352` (`log_at`), then `step365` (its box, the `Fault::OutOfMemory` tail, or `put_witness`). `body`: the arm's
`BodyOk`, given its callees' contracts.
-/

namespace X86.Pilot.AHxWh

open X86 X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
open X86.Pilot.AHxWit (pwL)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Arm 7**: `WitnessHeap` puts the advice witness `name` into `len` cells from `log_at`'s result plus `lo`. -/
theorem body {k : Nat} (hp : Placed code k) (hlog : Spec (Labels.label logL) ExecLogAt.Pre ExecLogAt.PostM)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post)
    (hpw : Spec (Labels.label pwL) PWit.Pre PWit.Post) : BodyOk k 7 BP Q := fun _ hpre hb _ ha =>
  (step352 hp hlog hpre hb ha).bind fun _ hH => step365 hp hfault hpw hpre hb hH

end

end X86.Pilot.AHxWh
