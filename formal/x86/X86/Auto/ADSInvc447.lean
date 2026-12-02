module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c447`'s invariant (version 1)

After the weights (`.L_49`): the high rounds' state before the first.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- After the weights. -/
structure I447 (K : Nat) (m : MachineData) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  vw : g 57 = BitVec.ofNat 64 (vars m)
  rl : g 56 = BitVec.ofNat 64 (lenAt d.dmem (fa m 144))
  hi : Hi K m n 0 d.dmem

/-- **Cut `c447`.** -/
def cutc447 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat
  μ := fun _ => 3 * 2 ^ 40
  inv := fun n => atc k Kc m t447 (I447 K m n)

end

end

end X86.Auto.ADS
