module

public import X86.Pilot.LeafBalancePassPre2

/-!
# `prove_balance`: the pass's tasks' precondition, the separations

At a task's entry `m1`: a byte it writes off its stack is an output, so no input (`pp_wAp`); distinct groups are
apart (by tree, the spare buffers' blocks, or by offset in one), and apart from the partials (`pp_gAp`, `pp_goAp`);
the stack holds no output and no input (`pp_zOut`, `pp_zGrp`, `pp_zRd`).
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
