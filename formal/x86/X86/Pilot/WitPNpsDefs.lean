module

public import X86.Pilot.WitPDefs
public import X86.Pilot.ConstraintsProveCuts

/-!
# `Witness::prove`: a block apart from the transcript, defined

`NPs`: a block holds none of the transcript's bytes and lies outside the transcript's vectors' blocks. `vb`: a
`Vec<F128>`'s block; `old`: the challenges' blocks (frame 784 and 808), allocated before the head.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Pilot.PushKit X86.Pilot.WitPDefs
open X86.Pilot.StackOpenDefs (at' PsBytes)
open X86.Pilot.ConstraintsProveCuts (PsCap)

@[expose] public section

/-- **A block apart from the transcript**: none of its bytes the transcript's or in its vectors' blocks. -/
def NPs (m : MachineData) (d : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, ¬PsBytes d (psP m) (p + BitVec.ofNat 64 i) ∧ ¬PsCap d (psP m) (p + BitVec.ofNat 64 i)

/-- A `Vec<F128>`'s block: its pointer and bytes. -/
def vb (d : DataMem) (v : BitVec 64) : BitVec 64 × Nat := (ptrAt d v, capAt d v * 16)

/-- The challenges' blocks, owned since before the head. -/
def old (m : MachineData) (d : DataMem) : List (BitVec 64 × Nat) := [vb d (at' (B m) 784), vb d (at' (B m) 808)]

end

end X86.Pilot.WitPHead
