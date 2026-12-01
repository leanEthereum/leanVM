module

public import X86.Pilot.LeafBalanceAS2

/-!
# `prove_balance`: after a call to `add_scalar` from the body, what every cut keeps

From what the caller sees of the call (`AF`): `Body` (`body_of_af`, with the prover state's bytes and blocks after the
call within its bytes, blocks and bytes new then), the owned blocks (`own_of_af`).
-/

namespace X86.Pilot.LeafBalanceAS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes PSOk)
open X86.Pilot.StackOpenHead (MkBytes StBytes)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceAS
