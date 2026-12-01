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

`StepsLeft`: the steps of `ConstraintsProveSteps.Steps` not proved before the switch to the verification-stabilized
binary (`TableOk`, the values `fold_state`'s tasks leave (`ValsOk`), `EvalOk`). The switch retired the proofs of the
other steps and the composition; what remains of the fold is `ConstraintsProveFoldHPre.preOk`,
`ConstraintsProveFoldHPost.postOk_of`, `ConstraintsProveFoldDefs.foldOk_of` and `ConstraintsProveFold3Defs.fold3_of`,
lemmas about the old code that no program theorem uses.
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
variable [XHostV] [AllocModel]

/-- **The steps not yet proved.** -/
structure StepsLeft (k K Kc D : Nat) : Prop where
  table : TableOk k K Kc D
  foldVals : ValsOk k K Kc D
  eval : EvalOk k K Kc D

end

end

end X86.Pilot.ConstraintsProveSteps
