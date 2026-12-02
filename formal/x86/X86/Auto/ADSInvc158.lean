module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c158`'s invariant (version 1)

After the children (`.L_14`): every cell observed (`f1`).
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- Every cell observed. -/
structure I158 (K : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  fs : Tr m d.dmem (f1 (I0 m))
  hp : Heap K m d.dmem [sv m] []
  sm : SumsAt m d.dmem

/-- **Cut `c158`.** -/
def cutc158 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Unit
  μ := fun _ => 9 * 2 ^ 40
  inv := fun _ => atc k Kc m t158 (I158 K m)

end

end

end X86.Auto.ADS
