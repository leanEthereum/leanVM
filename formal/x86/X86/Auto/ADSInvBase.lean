module

public import X86.Auto.ADSDefs
public import X86.Auto.ADSTpl
public import X86.Auto.Split
public import X86.Auto.Outer

/-!
# `aggregate_deferred_claims`: what every interface cut shares

The cuts run over the entry with `sums`' block erased (`E0`: `round` folds `sums` into a new block and frees the old
one), the outer ranges the callees' window below the frame (`Kc` bytes and the allocator's) and the registry
(`OA`), with the one-byte ranges `J` of the erased bytes (`atc`). The frame's base is 792 bytes below the entry's
RSP (`fa m o`: RSP's offset `o` after the prologue).

The model's states (`ADCuts`' `cellsTo`, `gl`, `lowWTo`, `rlo`, `rows0`, `wtsTo`, `rhi`) are stated over the
vectors' headers in the frame (`vecV`) and their blocks (`Heap`): the transcript at 512, the messages at 184, the
challenges at 72, the weights at 96, the low weights at 120, the rows at 144.

Version 1 of the invariants: every field is what the steps out of the cut are expected to need. A revision adds a
field (a stronger cut): the steps out of it carry over by `StepOk.mono` (`CutP.Imp.of_inv` with the projection);
the steps into it re-open.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- `sums`' block, which `round` frees. -/
def XB (m : MachineData) (a : BitVec 64) : Prop := InRange (sBlk m).1 (sBlk m).2 a

/-- The entry with `sums`' block erased. -/
noncomputable abbrev E0 (m : MachineData) : MachineData := eraseM m (XB m)

/-- The outer ranges: the callees' window below the frame (`Kc` bytes), the registry. -/
noncomputable abbrev OA (Kc : Nat) (m : MachineData) : List (BitVec 64 × Nat) := allocO (E0 m) 800 Kc

/-- **An interface cut**: template `t`, invariant `I` over the ghosts and the machine. -/
def atc (k Kc : Nat) (m : MachineData) (t : Cut2H) (I : (Nat → BitVec 64) → MachineData → Prop)
    (st : MachineState) : Prop :=
  ∃ J, J1 (E0 m) J ∧ ∃ g, At2H k (E0 m) 800 (OA Kc m ++ J) t I g st

/-- Frame address `o` (RSP's offset after the prologue). -/
def fa (m : MachineData) (o : Nat) : BitVec 64 := rspOf m - 792#64 + BitVec.ofNat 64 o

/-- The model's input. -/
abbrev I0 (m : MachineData) : In := inOf m

/-- The transcript at the frame's 512, its held challenge's word zero. -/
def Tr (m : MachineData) (d : DataMem) (f : Fs) : Prop := fsOf d (fa m 512) = f ∧ word d (fa m 512) = 0

/-- The vectors' headers: `sums`, the messages, the challenges, the low weights. -/
def hsLo (m : MachineData) : List (BitVec 64) := [sv m, fa m 184, fa m 72, fa m 120]

/-- And the rows, the weights. -/
def hsHi (m : MachineData) : List (BitVec 64) := hsLo m ++ [fa m 144, fa m 96]

/-- **After the low rounds**: the transcript, the messages, the challenges, `sums` and the low weights folded ten
times (nonce `n`). -/
structure Lo10 (K : Nat) (m : MachineData) (n : Nat) (d : DataMem) : Prop where
  nonce : IsNonce (f1 (I0 m)) lamBits n
  us : vecV d (sv m) = (rlo gS (I0 m) n 10).2.2.2.1
  lw : vecV d (fa m 120) = (rlo gS (I0 m) n 10).2.2.2.2

/-- **The high rounds' state after `j`** (the rows and the weights the low rounds and the claims gave): the
transcript, the messages, the challenges, the rows, the weights; the vectors' blocks apart. -/
structure Hi (K : Nat) (m : MachineData) (n j : Nat) (d : DataMem) : Prop where
  lo : Lo10 K m n d
  fs : Tr m d (rhi gS (I0 m) n j).2.2.1
  hp : Heap K m d (hsHi m) []
  ms : vecV d (fa m 184) = ofW (BitVec.ofNat 64 n) :: (rlo gS (I0 m) n 10).1 ++ (rhi gS (I0 m) n j).1
  cs : vecV d (fa m 72) = (rlo gS (I0 m) n 10).2.1 ++ (rhi gS (I0 m) n j).2.1
  rows : vecV d (fa m 144) = (rhi gS (I0 m) n j).2.2.2.1
  wts : vecV d (fa m 96) = (rhi gS (I0 m) n j).2.2.2.2

end

end

end X86.Auto.ADS
