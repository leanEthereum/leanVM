module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c295`'s invariant (version 1)

The low rounds' loop (`.L_30`) at round `j < 10`.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The low rounds' loop at round `j`. -/
structure I295 (K : Nat) (m : MachineData) (n j : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  nonce : IsNonce (f1 (I0 m)) lamBits n
  lt : j < 10
  vw : g 57 = BitVec.ofNat 64 (vars m)
  left : g 27 = BitVec.ofNat 64 (10 - j)
  fs : Tr m d.dmem (rlo gS (I0 m) n j).2.2.1
  hp : Heap K m d.dmem (hsLo m) []
  ms : vecV d.dmem (fa m 184) = ofW (BitVec.ofNat 64 n) :: (rlo gS (I0 m) n j).1
  cs : vecV d.dmem (fa m 72) = (rlo gS (I0 m) n j).2.1
  us : vecV d.dmem (sv m) = (rlo gS (I0 m) n j).2.2.2.1
  lw : vecV d.dmem (fa m 120) = (rlo gS (I0 m) n j).2.2.2.2

/-- **Cut `c295`.** -/
def cutc295 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat × Nat
  μ := fun p => 6 * 2 ^ 40 + (10 - p.2)
  inv := fun p => atc k Kc m t295 (I295 K m p.1 p.2)

end

end

end X86.Auto.ADS
