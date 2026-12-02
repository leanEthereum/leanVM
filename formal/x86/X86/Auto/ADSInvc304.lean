module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c304`'s invariant (version 1)

After the low rounds.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- After the low rounds. -/
structure I304 (K : Nat) (m : MachineData) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  vw : g 57 = BitVec.ofNat 64 (vars m)
  lo : Lo10 K m n d.dmem
  fs : Tr m d.dmem (rlo gS (I0 m) n 10).2.2.1
  hp : Heap K m d.dmem (hsLo m) []
  ms : vecV d.dmem (fa m 184) = ofW (BitVec.ofNat 64 n) :: (rlo gS (I0 m) n 10).1
  cs : vecV d.dmem (fa m 72) = (rlo gS (I0 m) n 10).2.1

/-- **Cut `c304`.** -/
def cutc304 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat
  μ := fun _ => 5 * 2 ^ 40
  inv := fun n => atc k Kc m t304 (I304 K m n)

end

end

end X86.Auto.ADS
