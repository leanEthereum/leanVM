module

public import X86.Pilot.ConstraintsProveEntry2

/-!
# `constraints::prove`: the steps left

`Steps` with `EntryOk` (`ConstraintsProveEntry.entryOk`), `MaxOk` (`ConstraintsProveMax.maxOk`) and `InitOk`
(`ConstraintsProveInit.initOk`) proved: the eleven steps not yet proved, and the whole from them.
-/

namespace X86.Pilot.ConstraintsProveSteps

open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveInit X86.Pilot.ConstraintsProveEntry

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The steps not yet proved.** -/
structure StepsLeft (k K Kc D : Nat) : Prop where
  alloc : AllocOk k K Kc D
  setup : SetupOk k K Kc D
  roundHead : RoundHeadOk k K Kc D
  table : TableOk k K Kc D
  combine : CombineOk k K Kc D
  accum : AccumOk k K Kc D
  shrink : ShrinkOk k K Kc D
  poly : PolyOk k K Kc D
  bind : BindOk k K Kc D
  eval : EvalOk k K Kc D
  free : FreeOk k K Kc D

/-- The steps, the proved ones added. -/
theorem StepsLeft.steps {k K Kc D : Nat} (h : StepsLeft k K Kc D) : Steps k K Kc D :=
  ⟨entryOk, maxOk, h.alloc, initOk, h.setup, h.roundHead, h.table, h.combine, h.accum, h.shrink, h.poly, h.bind,
    h.eval, h.free⟩

end

end

end X86.Pilot.ConstraintsProveSteps
