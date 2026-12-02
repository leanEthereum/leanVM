module

public import X86.Auto.ADSInvBase

/-!
# `aggregate_deferred_claims`: cut `c239`'s invariant (version 1)

The low weights' loop (`.L_20`) at claim `i`, nonce `n`: the low weights of claims `< i`, `powers`' block.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The low weights' loop at claim `i`. -/
structure I239 (K : Nat) (m : MachineData) (n i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  nonce : IsNonce (f1 (I0 m)) lamBits n
  lt : i < nc m
  r12 : g 40 = BitVec.ofNat 64 (16 * (nc m - i))
  r14 : g 41 = BitVec.ofNat 64 (40 * i)
  rbp : g 42 = BitVec.ofNat 64 (1024 * i)
  r15 : g 43 = g 48 + BitVec.ofNat 64 (16 * i)
  lwp : g 44 = ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (16384 * i)
  n40 : g 45 = BitVec.ofNat 64 (40 * nc m)
  rest : g 46 = BitVec.ofNat 64 (lenAt d.dmem (fa m 120) + 1024 - 1024 * i)
  lwn : g 47 = BitVec.ofNat 64 (lenAt d.dmem (fa m 120))
  fs : Tr m d.dmem (gl (I0 m) n).1
  pw : nc m ≤ (g 49).toNat ∧ ∀ t < nc m,
    word128 d.dmem (g 48 + BitVec.ofNat 64 (16 * t)) = FieldPowers.powF gS (gl (I0 m) n).2 t
  hp : Heap K m d.dmem (hsLo m) [(g 48, 16 * (g 49).toNat)]
  ms : vecV d.dmem (fa m 184) = [ofW (BitVec.ofNat 64 n)]
  cs : vecV d.dmem (fa m 72) = []
  lw : vecV d.dmem (fa m 120) = lowWTo gS (I0 m) (gl (I0 m) n).2 i
  sm : SumsAt m d.dmem

/-- **Cut `c239`.** -/
def cutc239 (k K Kc : Nat) (m : MachineData) : CutP MachineState where
  P := Nat × Nat
  μ := fun p => 8 * 2 ^ 40 + (nc m - p.2)
  inv := fun p => atc k Kc m t239 (I239 K m p.1 p.2)

end

end

end X86.Auto.ADS
