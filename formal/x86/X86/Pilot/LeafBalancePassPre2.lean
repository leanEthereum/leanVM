module

public import X86.Pilot.LeafBalancePassPre1

/-!
# `prove_balance`: the pass's tasks' precondition, the mapped ranges

At a task's entry `m1` over `s..e` of the pass's `dispatch` (`P1095` at `st0`, the call's state `d1`): its stack, the
closure's environments (frame ranges, apart), `r`'s alignment, the blocks, `span`, each tree's rows (a multiple of
128 values) and `ones`, `Acc8::reduce`'s table, the range's partials and groups: mapped and not wrapping.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.NC13Model
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section


end

end X86.Pilot.LeafBalanceRound
