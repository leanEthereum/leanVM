module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c77`'s invariant (version 1)

The children's loop (`.L_5`) at child `i`: the count's cells and children `< i` observed.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The children's loop at child `i`. -/
structure I77 (K : Nat) (m : MachineData) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  child : g 26 = BitVec.ofNat 64 i
  count : g 28 = BitVec.ofNat 64 (npi m)
  lt : i < npi m
  fs : Tr m d.dmem (obsAll (f0 (I0 m)) (cellsTo (I0 m) i))
  hp : Heap K m d.dmem [sv m] []
  sm : SumsAt m d.dmem

/-- **Cut `c77`.** -/
def cutc77 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat
  μ := fun i => 10 * 2 ^ 40 + (npi m - i)
  inv := fun i => atc k Kc m t77 (I77 K m i)

end

end

end X86.Auto.ADS
