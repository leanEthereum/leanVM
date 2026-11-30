module

public import X86.Pilot.ConstraintsProveEntry2
public import X86.Pilot.ConstraintsProveRoundHead
public import X86.Pilot.ConstraintsProveShrink
public import X86.Pilot.ConstraintsProveCombine
public import X86.Pilot.ConstraintsProveAlloc
public import X86.Pilot.ConstraintsProveSetup
public import X86.Pilot.ConstraintsProveFree
public import X86.Pilot.ConstraintsProveAccum3
public import X86.Pilot.ConstraintsProveBind1
public import X86.Pilot.ConstraintsProveTail2
public import X86.Pilot.ConstraintsProveFoldTail1
public import X86.Pilot.ConstraintsProveFold3u
public import X86.Pilot.ConstraintsProveFoldH
public import X86.Pilot.ConstraintsProveFoldHPost

/-!
# `constraints::prove`: the steps left

`Steps` with `EntryOk` (`ConstraintsProveEntry.entryOk`), `MaxOk` (`ConstraintsProveMax.maxOk`), `AllocOk`
(`ConstraintsProveAlloc.allocOk`), `InitOk` (`ConstraintsProveInit.initOk`), `SetupOk`
(`ConstraintsProveSetup.setupOk`), `RoundHeadOk` (`ConstraintsProveRoundHead.roundHeadOk`), `CombineOk`
(`ConstraintsProveCombine.combineOk`), `AccumOk` (`ConstraintsProveAccum3.accumOk`), `ShrinkOk`
(`ConstraintsProveShrink.shrinkOk`), `PolyOk` (`ConstraintsProvePoly7.polyOk`) and `FreeOk`
(`ConstraintsProveFree.freeOk`) proved, `BindOk` from `FoldOk` and `TailOk` (`ConstraintsProveBind1.bindOk_of`, a
table not joined and `TailOk` (`ConstraintsProveTail2.tailOk`) proved), `FoldOk` from `FoldHeadOk` (to `fold_state`'s
`dispatch` return; `ConstraintsProveFoldH.foldHeadOk_of` from `ConstraintsProveFoldHPre.preOk` and
`ConstraintsProveFoldHPost.postOk_of`, which leaves the tasks' values, `ValsOk`) and `FoldTailOk`
(`ConstraintsProveFoldDefs.foldOk_of`), `FoldTailOk` off eight rows proved
(`ConstraintsProveFoldTail1.tailN`), at eight rows from `To718Ok` (`ConstraintsProveFold3u.to718Ok`), `To722Ok`
(`ConstraintsProveFold3b.to722Ok`) and `From722Ok` (`ConstraintsProveFold3c.from722Ok`) by
`ConstraintsProveFold3Defs.fold3_of`: the steps not yet proved, and the whole from them.
-/

namespace X86.Pilot.ConstraintsProveSteps

open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveInit X86.Pilot.ConstraintsProveEntry
open X86.Pilot.ConstraintsProveRoundHead X86.Pilot.ConstraintsProveShrink X86.Pilot.ConstraintsProveCombine
open X86.Pilot.ConstraintsProveAlloc X86.Pilot.ConstraintsProveSetup X86.Pilot.ConstraintsProveFree
open X86.Pilot.ConstraintsProveAccum3 (accumOk)
open X86.Pilot.ConstraintsProvePoly7 (polyOk)
open X86.Pilot.ConstraintsProveFoldDefs (foldOk_of)
open X86.Pilot.ConstraintsProveFoldHDefs (ValsOk)
open X86.Pilot.ConstraintsProveFoldH (foldHeadOk_of)
open X86.Pilot.ConstraintsProveFoldHPre (preOk)
open X86.Pilot.ConstraintsProveFoldHPost (postOk_of)
open X86.Pilot.ConstraintsProveFold3Defs (fold3_of)
open X86.Pilot.ConstraintsProveFold3u (to718Ok)
open X86.Pilot.ConstraintsProveFold3b (to722Ok)
open X86.Pilot.ConstraintsProveFold3c (from722Ok)
open X86.Pilot.ConstraintsProveFoldTail1 (foldTailOk_of)
open X86.Pilot.ConstraintsProveTail2 (tailOk)
open X86.Pilot.ConstraintsProveBind1 (bindOk_of)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The steps not yet proved.** -/
structure StepsLeft (k K Kc D : Nat) : Prop where
  table : TableOk k K Kc D
  foldVals : ValsOk k K Kc D
  eval : EvalOk k K Kc D

/-- The steps, the proved ones added. -/
theorem StepsLeft.steps {k K Kc D : Nat} (h : StepsLeft k K Kc D) : Steps k K Kc D :=
  ⟨entryOk, maxOk, allocOk, initOk, setupOk, roundHeadOk, h.table, combineOk, accumOk, shrinkOk, polyOk,
    bindOk_of (foldOk_of (foldHeadOk_of preOk (postOk_of h.foldVals))
      (foldTailOk_of (fold3_of to718Ok to722Ok from722Ok))) tailOk, h.eval, freeOk⟩

end

end

end X86.Pilot.ConstraintsProveSteps
