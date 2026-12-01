module

public import X86.Pilot.LeafBalancePass979A

/-!
# `prove_balance`: the setup from `r`'s splat to the pass's `dispatch` (979 to 1095)

`step979`: the divisions (`chain979`), then walk `wX3` (the views, their counts' max, the blocks): with no task straight
to the call (the partials dangling, 8); else `__rust_alloc` (`allocTo1071`) and walk `wY` (`step1071`). `s979`:
`S979`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalancePW X86.Code.F.Leaf_prove_balance_bdf7219a
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
