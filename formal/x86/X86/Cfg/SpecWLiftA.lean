module

public import X86.Cfg.SpecWLiftKit

/-!
# `Terms::lift`'s pool task, every step's writes confined: the prologue, `memset`, the patterns

The pilot's `entry`, `memsetStep`, `zStep`, `pStep`, `fStep`, `gtStep`, `cStep` (`field::mul`, which writes
nothing) over `wstep (Wt m)`.
-/

namespace X86.Pilot.LiftSteps1

open X86.Sym X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo X86.Pilot.LiftLemmas

@[expose] public section

section
variable [XHostV]

/-! ## `memset` -/

/-! ## The patternsW' start -/

end

end

end X86.Pilot.LiftSteps1

namespace X86.Pilot.LiftSteps1b

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1

@[expose] public section

section
variable [XHostV]

/-! ## Back from `field::mul` -/

/-! ## The `g` test -/

end

end

end X86.Pilot.LiftSteps1b

namespace X86.Pilot.LiftSteps1c

open X86.Sym X86.Model X86.Code.F.New_call_95ffed1d X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

section
variable [XHostV]

end

end

end X86.Pilot.LiftSteps1c
