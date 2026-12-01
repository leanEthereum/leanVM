module

public import X86.Pilot.LeafBalanceSpFree

/-!
# `prove_balance`: a spare buffer's header written (938 to 911 or 952)

`finC`: from `M938`, a walk writing tree `t`'s header (the length needed as capacity and length, the fresh block as
pointer) ends the turn (`SpF t`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
