module

public import X86.Pilot.ADCallees

/-!
# `round`'s contract as `aggregate_deferred_claims` takes it

The same statement as `DRd.Pre` and `DRd.Post` (`DRdDefs.lean`, where `deferred::round` is proved), restated here so
that `ADCuts.Calls` need not import `DRdDefs` (which imports `ADKit`, hence `ADCuts`); the bodies are identical, so
`SweepADProgram` passes `DRd`'s contract by definitional unfolding.
-/

namespace X86.Pilot.ADRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADModel
open X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [AllocModel]

/-- The bytes that may differ at the return (`DRd.Dty`). -/
def Dty (K : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 232 q ∨ InAny ((hdrs m).map fun v => (v, 24)) q ∨ InAny (blks m) q ∨ InRange base size q ∨
    InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none

/-- A block each byte of which was in an old block or not data memory (`DRd.NewB`). -/
def NewB (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  ∀ i < r.2, InAny (blks m) (r.1 + BitVec.ofNat 64 i) ∨ m.dmem.get? (r.1 + BitVec.ofNat 64 i) = none

variable [XHostV]

/-- **`round`'s precondition** (`DRd.Pre`). -/
structure Pre (K : Nat) (m : MachineData) : Prop where
  rd : RoundAD.Pre K m
  g0 : word m.dmem (selfOf m) = 0
  u2 : 2 ≤ lenAt m.dmem (uOf m)
  kLo : 784 ≤ K
  rcNw : NoWrap (KeccakF.tbl KeccakF.rcL) 192
  /-- `fold`'s table apart from the registry (`DRd.Pre.tG`). -/
  tG : Apart (Labels.label ".LCPI.Leaves_4f5325c5.5").toBitVec 16 base size
  /-- The vectors' headers apart from the registry (`DRd.Pre.hG`). -/
  hG : ∀ v ∈ hdrs m, Apart v 24 base size
  /-- The state apart from the registry (`DRd.Pre.sG`). -/
  sG : Apart (selfOf m) 232 base size

/-- **`round`'s postcondition** (`DRd.Post`). -/
def Post (K : Nat) (m m' : MachineData) : Prop :=
  fsOf m'.dmem (selfOf m) = (smp m).1 ∧
    (∀ v ∈ hdrs m, VecAt m'.dmem v 16 ∧ NewB m (blkR m'.dmem v 16)) ∧
    vecV m'.dmem (msOf m) = vecV m.dmem (msOf m) ++ [(msg m).1, (msg m).2] ∧
    vecV m'.dmem (csOf m) = vecV m.dmem (csOf m) ++ [(smp m).2] ∧
    vecV m'.dmem (uOf m) = foldT gS (vecV m.dmem (uOf m)) (smp m).2 ∧
    vecV m'.dmem (mOf m) = foldT gS (vecV m.dmem (mOf m)) (smp m).2 ∧
    Sep ((selfOf m, 232) :: (hdrs m).map (fun v => (v, 24)) ++ (hdrs m).map (fun v => blkR m'.dmem v 16) ++
      [(W K m, stack + K + 8), (base, size)]) ∧
    SameOutside m.dmem m'.dmem (Dty K m) ∧
    SavedOut m m' (InAny (blks m))

end

end

end X86.Pilot.ADRound
