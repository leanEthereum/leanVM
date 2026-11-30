module

public import X86.Pilot.WitPHeadRep
public import X86.Pilot.ConstraintsProveCuts

/-!
# `Witness::prove`'s head: the blocks a cut owns, defined

`OwnB old rs`: the blocks `rs` pairwise apart, apart from `old` (`old`: the challenges' blocks), each `NPs`
(`WitPNpsDefs`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Pilot.PushKit X86.Pilot.WitPDefs
open X86.Pilot.StackOpenDefs (at' PsBytes)
open X86.Pilot.ConstraintsProveCuts (PsCap)

@[expose] public section

/-- **The blocks a cut owns** (`rs`): pairwise apart, apart from the blocks `old`, apart from the transcript. -/
structure OwnB (m : MachineData) (d : DataMem) (old rs : List (BitVec 64 × Nat)) : Prop where
  sep : rs.Pairwise fun a b => a.2 ≠ 0 → b.2 ≠ 0 → Apart a.1 a.2 b.1 b.2
  old : ∀ r ∈ rs, ∀ o ∈ old, r.2 ≠ 0 → o.2 ≠ 0 → Apart r.1 r.2 o.1 o.2
  ps : ∀ r ∈ rs, NPs m d r.1 r.2

end

end X86.Pilot.WitPHead
