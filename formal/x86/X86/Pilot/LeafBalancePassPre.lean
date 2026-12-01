module

public import X86.Pilot.LeafBalancePassPre4

/-!
# `prove_balance`: the pass's tasks' precondition (`passPre`)

`New_call_13`'s precondition (`NC13SpecY.PreY`: `PreX` and `EqPre`) at the entry of every range of the pass's
`dispatch`, from the cut at the call (`P1095`), the call's state and `TaskIn`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.NC13Model

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

end

end

end X86.Pilot.LeafBalanceRound
