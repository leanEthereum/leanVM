module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c279`'s invariant (version 1)

After the low weights (`.L_27`), nonce `n`: every claim's low weights, `powers`' block still held.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- After the low weights. -/
structure I279 (K : Nat) (m : MachineData) (n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  nonce : IsNonce (f1 (I0 m)) lamBits n
  fs : Tr m d.dmem (gl (I0 m) n).1
  hp : Heap K m d.dmem (hsLo m) [(g 48, 16 * (g 49).toNat)]
  ms : vecV d.dmem (fa m 184) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV d.dmem (fa m 72) = []
  lw : vecV d.dmem (fa m 120) = lowW gS (I0 m) (gl (I0 m) n).2
  sm : SumsAt m d.dmem

/-- **Cut `c279`.** -/
def cutc279 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat
  μ := fun _ => 7 * 2 ^ 40
  inv := fun n => atc k Kc m t279 (I279 K m n)

end

end

end X86.Auto.ADS
