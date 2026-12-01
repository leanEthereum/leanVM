module

public import X86.Cfg.SpecWLiftA
public import X86.Cfg.SpecWLiftB
public import X86.Cfg.SpecWLiftC

/-!
# `Terms::lift`'s pool task, every step's writes confined: the loops and the contract

The pilot's loops and `spec` over `wstep (Wt m)`: `SpecW` with `Wt` the `Post`'s frame.
-/

namespace X86.Pilot.LiftSpec

open X86.Sym X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo X86.Pilot.LiftSteps1
  X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1d X86.Pilot.LiftSteps1e X86.Pilot.LiftSteps2
  X86.Pilot.LiftSteps2b X86.Pilot.LiftSteps2c X86.Pilot.LiftSteps2d X86.Pilot.LiftSteps2e X86.Pilot.LiftSteps2f

@[expose] public section

section
variable [XHostV]

end

end

end X86.Pilot.LiftSpec
