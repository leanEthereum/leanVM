module

public import X86.Pilot.LeafBalanceSpTurnKit
public import X86.Pilot.LeafBalanceSpTurn0

/-!
# `prove_balance`: the spare buffers' loop, tree 1's turn

`turn1`: from the loop's head at tree 1 (`P911 1`) to tree 2's head: the length test (`wS1`, `skipF`), or the
fresh block (`allocTo934`), the old block dropped (`wT1`: `zeroM`, or `free` and `freeM`), the header (`hdrF`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceSW X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
