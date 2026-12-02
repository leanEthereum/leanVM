module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c418`'s invariant (version 1)

The weights' loop (`.L_45`) at claim `i`: the rows, the weights of claims `< i`.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The weights' loop at claim `i`. -/
structure I418 (K : Nat) (m : MachineData) (n i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  vw : g 57 = BitVec.ofNat 64 (vars m)
  lo : Lo10 K m n d.dmem
  lt : i < nc m
  r12 : g 50 = BitVec.ofNat 64 (40 * i)
  r13 : g 51 = g 55 + BitVec.ofNat 64 (8 + 16 * i)
  wn : g 52 = BitVec.ofNat 64 (lenAt d.dmem (fa m 96))
  wp : g 53 = ptrAt d.dmem (fa m 96)
  n40 : g 54 = BitVec.ofNat 64 (40 * nc m)
  lwp : g 55 = ptrAt d.dmem (fa m 120)
  fs : Tr m d.dmem (rlo gS (I0 m) n 10).2.2.1
  hp : Heap K m d.dmem (hsHi m) []
  ms : vecV d.dmem (fa m 184) = ofW (BitVec.ofNat 64 n) :: (rlo gS (I0 m) n 10).1
  cs : vecV d.dmem (fa m 72) = (rlo gS (I0 m) n 10).2.1
  rows : vecV d.dmem (fa m 144) = rows0 gS (I0 m) n
  wts : vecV d.dmem (fa m 96) = wtsTo gS (I0 m) (rlo gS (I0 m) n 10).2.2.2.2 i

/-- **Cut `c418`.** -/
def cutc418 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat × Nat
  μ := fun p => 4 * 2 ^ 40 + (nc m - p.2)
  inv := fun p => atc k Kc m t418 (I418 K m p.1 p.2)

end

end

end X86.Auto.ADS
