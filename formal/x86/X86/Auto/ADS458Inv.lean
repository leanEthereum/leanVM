module

public import X86.Auto.ADSInvc458
public import X86.Auto.ADS458Walks

/-!
# `aggregate_deferred_claims`, step `c458`: the invariant after `round`
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- After the round at `j`: the high rounds' state after `j + 1`, the counter not yet decremented. -/
structure IA (K : Nat) (m : MachineData) (n j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  vw : g 57 = BitVec.ofNat 64 (vars m)
  lt : 10 + j < vars m
  left : g 34 = BitVec.ofNat 64 (vars m - 10 - j)
  hi : Hi K m n (j + 1) d.dmem

/-- The cut after `round`, over the loop's parameter. -/
def cutA (k K Kc : Nat) (m : MachineData) (p : Nat × Nat) : Unit → CutP MachineState := fun _ =>
  { P := Unit, μ := fun _ => 0, inv := fun _ => atc k Kc m r1 (IA K m p.1 p.2) }

end

end

end X86.Auto.ADS
