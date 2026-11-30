module

public import X86.Pilot.WitPHeadRep
public import X86.Pilot.ConstraintsProveCuts

/-!
# `Witness::prove`'s head: the blocks a cut owns, defined

`NPs`: a block holds none of the transcript's bytes and lies outside the transcript's vectors' blocks. `OwnB old rs`:
the blocks `rs` pairwise apart, apart from `old` (`old`: the challenges' blocks), each `NPs`.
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

/-- **The blocks a cut owns** (`rs`): pairwise apart, apart from the blocks `old`, apart from the transcript. -/
structure OwnB (m : MachineData) (d : DataMem) (old rs : List (BitVec 64 × Nat)) : Prop where
  sep : rs.Pairwise fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2
  old : ∀ r ∈ rs, ∀ o ∈ old, r.2 ≠ 0 → o.2 ≠ 0 → Apart r.1 r.2 o.1 o.2
  ps : ∀ r ∈ rs, NPs m d r.1 r.2

/-- The challenges' blocks, owned since before the head. -/
def old (m : MachineData) (d : DataMem) : List (BitVec 64 × Nat) := [vb d (at' (B m) 784), vb d (at' (B m) 808)]

end

end X86.Pilot.WitPHead
