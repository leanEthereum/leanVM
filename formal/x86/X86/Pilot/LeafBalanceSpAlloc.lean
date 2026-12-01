module

public import X86.Pilot.LeafBalanceSpFresh
public import X86.Pilot.LeafBalanceSpFam
public import X86.Pilot.LeafBalanceW5
public import X86.Pilot.LeafBalanceL852

/-!
# `prove_balance`: a spare buffer's fresh block (924 to 934)

`allocTo934`: back from `__rust_alloc(16 need, 8)` (non-null), walk `w924` builds the `filled` closure at frame 672
(the zero at 160, the block) and calls `dispatch`; back from it, the block owned besides the others (`M934`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- The steps' frame writes: the return slot, the value cell, the closure. -/
def limA : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 192, 208), (0, 704, 720)]

end

end

end X86.Pilot.LeafBalanceRound
