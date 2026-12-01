module

public import X86.Pilot.NC13BodyA2
public import X86.Pilot.NC13BodyLanes

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): `s270` with `lanes`' call step
-/

namespace X86.Pilot.NC13BodyA3

open X86.Sym X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyA2

@[expose] public section

section
variable [XHostV]

/-- **Back from a half group's `known`**: in `ones`, the next half group or the group's end; else `lanes`. -/
theorem s270 {k : Nat} (hp : Placed code k) (hln : Spec (Labels.label lanesL) SplitEqLanes.Pre SplitEqLanes.Post) :
    S270 k :=
  s270' hp NC13BodyLanes.lanes_step hln

end

end

end X86.Pilot.NC13BodyA3
