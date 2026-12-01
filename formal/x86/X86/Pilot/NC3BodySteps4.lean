module

public import X86.Pilot.NC3BodySteps1
public import X86.Pilot.NC3BodyKit2
public import X86.Pilot.NC3BodyWalks2

/-!
# `product::polynomial`'s pool task (`New_call_3`): a row's head

Row `r`'s head (145) to its first step's (152) (`s145`).
-/

namespace X86.Pilot.NC3BodySteps4

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_b312df2e X86.Pilot.NC3Walks X86.Pilot.NC3Model
open X86.Pilot.NC3Kit X86.Pilot.NC3Entry X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3BodyModel
open X86.Pilot.NC3BodyCuts X86.Pilot.NC3BodyKit X86.Pilot.NC3BodyKit2 X86.Pilot.NC3BodyIface
open X86.Pilot.NC3BodyWalks2

@[expose] public section

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC3BodySteps4
