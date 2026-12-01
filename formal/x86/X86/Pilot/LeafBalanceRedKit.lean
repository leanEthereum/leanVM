module

public import X86.Pilot.LeafBalanceRedDefs

/-!
# `prove_balance`: the reduce's cuts through its writes

`XR`'s bytes as numbers (`xr_num`): below the frame's base or in its scratch ranges 160, 672 and 1216, so every other
frame range, the saved registers' words and the owned blocks miss them. `Sh.keep`: the shared facts through writes in
`XR`.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE eAt)

@[expose] public section

section
variable [XHostV] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

end

end

end X86.Pilot.LeafBalanceRound
