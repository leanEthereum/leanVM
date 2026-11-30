module

public import X86.Pilot.NC4BodyWalks5
public import X86.Cfg.SpecWKit

/-!
# `skip::sums`' fold body: the writes of `wT` from 117
-/

namespace X86.Pilot.NC4BodyWalks5

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyWalks4
open X86.Pilot.EmbedRunModel (knownOf)

@[expose] public section

theorem wT_w09 : ∀ u < 13, allWithin (wT (117 + u)) [(0, 0, 92032)] = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks5
