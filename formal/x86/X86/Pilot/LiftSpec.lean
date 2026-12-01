module

public import X86.Pilot.LiftSteps1
public import X86.Pilot.LiftSteps2f

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): the contract

The steps joined by nested loops (`Sym.loop`), innermost first: `fold_row`'s bytes (measure `rows - b`), a run's
elements (`runN - j`), a part's runs (`len - done`), the rings (`rings - i`), a pattern's vector turns (`8 - t`) and
claims (`|claims| - r`), the patterns (`|patterns| - p`), the blocks (`e - h`); then the entry, the exit, `spec`.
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
