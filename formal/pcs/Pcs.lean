module

public import Pcs.Statement.Theorems
public import Pcs.Whir.Params.Opening
public import Pcs.Whir.Complete.Scheme
public import Pcs.Bridge.StackedWhirCut
public import Pcs.Bridge.StackedWhirPaper
public import Pcs.Whir.Sound.DescentT

public section

/-! # The end theorems of the polynomial commitment scheme

`Pcs.theorems_hold` proves `Pcs.Statement.Theorems` (`Pcs/Statement/Theorems.lean`): the stacked
opening is sound, by the deployed WHIR opening (`LeanVM.Protocol.Whir.Params.stackedOpeningSound_holds`,
`Pcs/Whir/Params/Opening.lean`), and complete
(`LeanVM.Protocol.Whir.Complete.stackedOpeningComplete_holds`, `Pcs/Whir/Complete/Scheme.lean`);
stacked WHIR meets `iop`'s polynomial commitment interface at the deployed threshold, list bound
and descent extractor (`Pcs/Bridge/`: `stackedWhir_sound`, `stackedWhir_paperSound`,
`stackedWhirCut_sound`, `stackedWhir_complete`).
The build fails if its axiom footprint ever grows beyond Lean's three standard axioms. -/

open LeanVM.Protocol.Pcs LeanVM.Protocol.Whir.Params LeanVM.Protocol.Whir.Sound in
/-- **The end theorems of the polynomial commitment scheme**, `Pcs/Statement/Theorems.lean`. -/
theorem Pcs.theorems_hold : Pcs.Statement.Theorems where
  stackedOpeningSound := LeanVM.Protocol.Whir.Params.stackedOpeningSound_holds
  stackedOpeningComplete := LeanVM.Protocol.Whir.Complete.stackedOpeningComplete_holds
  stackedWhirSound :=
    have hs := stackedOpeningSoundWith_descent newtonNearDecoder
    ⟨thr0Of, listMax₀, descentExt newtonNearDecoder, hs, stackedWhir_sound hs,
      stackedWhir_paperSound hs, stackedWhirCut thr0Of listMax₀ newtonNearDecoder,
      stackedWhirCut_sound⟩
  stackedWhirComplete _ _ _ :=
    stackedWhir_complete LeanVM.Protocol.Whir.Complete.stackedOpeningComplete_holds

/-- info: 'Pcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pcs.theorems_hold

end
