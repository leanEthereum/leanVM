module

public import X86.Pilot.NC4BodyWalks5
public import X86.Cfg.SpecWKit

/-!
# `skip::sums`' fold body: the writes of `wT` from 104
-/

namespace X86.Pilot.NC4BodyWalks5

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyWalks4
open X86.Pilot.EmbedRunModel (knownOf)

@[expose] public section

theorem wT_w08 : ∀ u < 13, allWithin (wT (104 + u)) [(0, 0, 92032)] = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks5
