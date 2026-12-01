module

public import X86.Pilot.LeafBalanceRoundKit

/-!
# `prove_balance`: `Body` through a callee that allocates

`Body.fresh`: writes to the stack, the registry and bytes not data memory before, the registry's entries at data
memory kept: `Body` kept, the transcript's state and bytes, the prover state's vectors' blocks too.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes)

@[expose] public section

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.LeafBalanceRound
