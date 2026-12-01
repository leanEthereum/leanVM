module

public import X86.Pilot.LeafBalanceRootKit

/-!
# `prove_balance`: a tree's root, `Pop` through a call and `field::mul`'s table

`popKeep`: `Pop` through a walk and a callee writing only the call's return slot and below the frame. `tbl_at`:
`G_SPILL` at every cut, read only (`Pre.gs`); `fmPre`: `field::mul`'s precondition at a call from the body.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- The bytes below the frame's base: the return slot and what callees write. -/
def Low (m : MachineData) (q : BitVec 64) : Prop := InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat

end

end

end X86.Pilot.LeafBalanceRoot
