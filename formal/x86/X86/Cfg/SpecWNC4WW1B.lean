module

public import X86.Pilot.NC4BodyWalks3
public import X86.Cfg.SpecWKit

/-!
# `skip::sums`' fold body: the writes of `wW 1`, last four
-/

namespace X86.Pilot.NC4BodyWalks3

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel2

@[expose] public section

theorem wW_w1B : ∀ z < 4, allWithin (wW 1 (z + 4)) [(0, 0, 92032)] = true := by decide +kernel

end

end X86.Pilot.NC4BodyWalks3
