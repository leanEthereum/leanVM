module

public import X86.Pilot.LeafBalanceSpKit
public import X86.Pilot.LeafBalanceR872Call

/-!
# `prove_balance`: a round's point through calls that make a fresh block

`freshStep`: from a point of a round (`RC`, its blocks owned), through writes to frame words outside `RC`'s, the
stack below the frame, the registry and bytes not data memory, with a fresh block `(p, n)` in the registry at the
end: `RC` kept, the block owned besides the others, the transcript kept.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- The bytes a step with calls may write: frame words, the stack below the frame, the registry, bytes not data
memory at its start. -/
def SW (K : Nat) (m : MachineData) (lim : List (Nat × Nat × Nat)) (d : DataMem) (q : BitVec 64) : Prop :=
  FW m lim q ∨ BW K m q ∨ InRange base size q ∨ d.get? q = none

end

end

end X86.Pilot.LeafBalanceRound
