module

public import X86.Pilot.ConstraintsProveEntry2
public import X86.Pilot.ConstraintsProveRoundHead
public import X86.Pilot.ConstraintsProveShrink
public import X86.Pilot.ConstraintsProveCombine
public import X86.Pilot.ConstraintsProveAlloc
public import X86.Pilot.ConstraintsProveSetup

/-!
# `constraints::prove`: the steps left

`Steps` with `EntryOk` (`ConstraintsProveEntry.entryOk`), `MaxOk` (`ConstraintsProveMax.maxOk`), `AllocOk`
(`ConstraintsProveAlloc.allocOk`), `InitOk` (`ConstraintsProveInit.initOk`), `SetupOk`
(`ConstraintsProveSetup.setupOk`), `RoundHeadOk` (`ConstraintsProveRoundHead.roundHeadOk`), `CombineOk`
(`ConstraintsProveCombine.combineOk`) and `ShrinkOk` (`ConstraintsProveShrink.shrinkOk`) proved: the six steps not yet
proved, and the whole from them.
-/

namespace X86.Pilot.ConstraintsProveSteps

open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveInit X86.Pilot.ConstraintsProveEntry
open X86.Pilot.ConstraintsProveRoundHead X86.Pilot.ConstraintsProveShrink X86.Pilot.ConstraintsProveCombine
open X86.Pilot.ConstraintsProveAlloc X86.Pilot.ConstraintsProveSetup

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The steps not yet proved.** -/
structure StepsLeft (k K Kc D : Nat) : Prop where
  table : TableOk k K Kc D
  accum : AccumOk k K Kc D
  poly : PolyOk k K Kc D
  bind : BindOk k K Kc D
  eval : EvalOk k K Kc D
  free : FreeOk k K Kc D

/-- The steps, the proved ones added. -/
theorem StepsLeft.steps {k K Kc D : Nat} (h : StepsLeft k K Kc D) : Steps k K Kc D :=
  ⟨entryOk, maxOk, allocOk, initOk, setupOk, roundHeadOk, h.table, combineOk, h.accum, shrinkOk, h.poly, h.bind,
    h.eval, h.free⟩

end

end

end X86.Pilot.ConstraintsProveSteps
