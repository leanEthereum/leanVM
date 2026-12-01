module

public import X86.Cfg.SpecWLiftKit

/-!
# `Terms::lift`'s pool task, every step's writes confined: the vector turns, the rings

The pilot's `vStep` (`mul_unreduced` into the frame), `v2Step` (`reduce` into the frame), `v3Step`, `r0Step`,
`rStep`, `dStep` over `wstep (Wt m)`.
-/

namespace X86.Pilot.LiftSteps1d

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

section
variable [XHostV]

end

end

end X86.Pilot.LiftSteps1d

namespace X86.Pilot.LiftSteps1e

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1d

@[expose] public section

section
variable [XHostV]

end

end

end X86.Pilot.LiftSteps1e

namespace X86.Pilot.LiftSteps2

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c
  X86.Pilot.LiftSteps1e

@[expose] public section

section
variable [XHostV]

/-! ## A ring's head -/

end

end

end X86.Pilot.LiftSteps2

namespace X86.Pilot.LiftSteps2b

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2

@[expose] public section

section
variable [XHostV]

end

end

end X86.Pilot.LiftSteps2b
