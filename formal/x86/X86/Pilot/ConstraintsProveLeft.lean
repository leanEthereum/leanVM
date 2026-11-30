module

public import X86.Pilot.ConstraintsProveInit
public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove_cc680035
public import X86.Sym
public import X86.Pilot.ConstraintsProveWalksA
public import X86.Pilot.ConstraintsProveShrinkKit
public import X86.Pilot.ConstraintsProveWalksE
public import X86.Pilot.ConstraintsProveKit3
public import X86.Pilot.ConstraintsProveWalksD
public import X86.Pilot.ConstraintsProveCall
public import X86.Pilot.ConstraintsProveSetupKit
public import X86.Pilot.ConstraintsProveSetupPre
public import X86.Pilot.ConstraintsProveEqTab
public import X86.Pilot.ConstraintsProveCallFree
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_f5c4ae36
public import X86.Code.F.New_call_9c1f59df
public import X86.Code.F.New_call_50580ca7
public import X86.Pilot.ConstraintsProveFreeKit
public import X86.Pilot.ConstraintsProveTailKit
public import X86.Pilot.ConstraintsProveFoldKit
public import X86.Pilot.ConstraintsProveFold3Defs
public import X86.Pilot.ConstraintsProveFold3uKit
public import X86.Pilot.ConstraintsProveFoldHDefs
public import X86.Pilot.NC38Model
public import X86.Sym.Div
public import X86.Pilot.ConstraintsProveRoundHead
public import X86.Pilot.ConstraintsProveAccum3
public import X86.Pilot.ConstraintsProveBind1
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

open X86.Pilot.ConstraintsProveMax X86.Pilot.ConstraintsProveInit
open X86.Pilot.ConstraintsProveRoundHead



open X86.Pilot.ConstraintsProveFoldDefs (foldOk_of)
open X86.Pilot.ConstraintsProveFoldHDefs (ValsOk)

open X86.Pilot.ConstraintsProveFoldHPre (preOk)
open X86.Pilot.ConstraintsProveFoldHPost (postOk_of)
open X86.Pilot.ConstraintsProveFold3Defs (fold3_of)







@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The steps not yet proved.** -/
structure StepsLeft (k K Kc D : Nat) : Prop where
  table : TableOk k K Kc D
  foldVals : ValsOk k K Kc D
  eval : EvalOk k K Kc D

end

end

end X86.Pilot.ConstraintsProveSteps
