module

public import X86.Pilot.LeafBalanceSpTurn2

/-!
# `prove_balance`: the spare buffers' loop (911 to 952), and the round's rest after it

`spareLoop`: the three turns, from tree 0's head to the loop's exit. `R952`: the round's rest from the exit (the pass,
the coefficients and the transcript, or the layer's end); `rrest`: `RRest` from it.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs
open X86.Pilot.LeafBalanceCuts
open X86.Code.F.Leaf_prove_balance_bdf7219a (code)

@[expose] public section

section
variable [XHostV] [AllocModel]

variable (C : LeafBalanceModel.Callees) (I : In) (k K Kc Kg D : Nat)

variable {C I k K Kc Kg D}

end

end

end X86.Pilot.LeafBalanceRound
