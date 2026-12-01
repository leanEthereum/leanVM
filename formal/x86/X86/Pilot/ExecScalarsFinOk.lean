module

public import X86.Pilot.ExecScalarsFinCopy
public import X86.Pilot.ExecScalarsRowCopy

/-!
# `cpu::execute::execute_scalars`: the end from its pieces

`finOk`: `FinOk` from the maximum (`MaxOk`), the copy (`CopyOk`, the result's bytes placed by the precondition) and
the rest (`RestOk`: from 1111 the frees of the hints table, `next`, the links' slots, `chains` and `edges`, the
`GPow`'s drop, the return with the contract's postcondition).
-/

namespace X86.Pilot.ExecScalarsFinOk

open X86 X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsLoop
open X86.Pilot.ExecScalarsFinMax X86.Pilot.ExecScalarsFinCopy

@[expose] public section

variable [AllocModel] [XHostV] {S : Sem} (GR : GRep S)

/-- **The rest of the end**: from the copy done (1111) to the return, the `Execution` the model's final state. -/
def RestOk (k : Nat) (BP : MachineData → Prop) : Prop :=
  ∀ m, BP m → ∀ sF st0 st, runW S (ctx m) (piOf m) = .ok sF → OutOk m → CpAt GR k m sF st0 st →
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post S m st'.data) st

/-- **The end** from its pieces. -/
theorem finOk {k : Nat} {BP : MachineData → Prop} (hmax : MaxOk GR k) (hcopy : CopyOk GR k)
    (hout : ∀ m, BP m → OutOk m) (hrest : RestOk GR k BP) : FinOk (GR := GR) k BP :=
  fun m hbp sF st hrun hD => Eventually.bind (hmax m sF st hD) fun st1 h1 =>
    Eventually.bind (hcopy m sF st1 (hout m hbp) h1) fun _ h2 => hrest m hbp sF st1 _ hrun (hout m hbp) h2

end

end X86.Pilot.ExecScalarsFinOk
