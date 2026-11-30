module

public import X86.Pilot.LeafBalanceL779
public import X86.Pilot.LeafBalanceL835
public import X86.Pilot.LeafBalanceL850
public import X86.Pilot.LeafBalanceL852

/-!
# `prove_balance`: a layer's start, proved (`layerOkOf`)

`LayerOk` from its four parts, each proved for `656 ≤ K` (the callees' windows below the frame: `grind`'s 648 bytes
below its return slot).
-/

namespace X86.Pilot.LeafBalanceLayer

open X86 X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceCuts

@[expose] public section

/-- **A layer's start** (779 to 872). -/
theorem layerOkOf [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}
    (hK : 656 ≤ K) : LayerOk C I k K Kc Kg D :=
  layerOk (l779 hK) (l835 hK) (l850 hK) (l852 hK)

end

end X86.Pilot.LeafBalanceLayer
