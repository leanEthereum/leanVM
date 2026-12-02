module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c458`'s invariant (version 1)

The high rounds' loop (`.L_51`) at round `j < vars - 10`.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The high rounds' loop at round `j`. -/
structure I458 (K : Nat) (m : MachineData) (n j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  vw : g 57 = BitVec.ofNat 64 (vars m)
  lt : 10 + j < vars m
  left : g 34 = BitVec.ofNat 64 (vars m - 10 - j)
  hi : Hi K m n j d.dmem

/-- **Cut `c458`.** -/
def cutc458 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat × Nat
  μ := fun p => 2 * 2 ^ 40 + (vars m - 10 - p.2)
  inv := fun p => atc k Kc m t458 (I458 K m p.1 p.2)

end

end

end X86.Auto.ADS
