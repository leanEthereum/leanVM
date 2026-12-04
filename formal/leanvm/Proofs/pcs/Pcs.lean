module

public import Pcs.Statement.Theorems
public import Pcs.Whir.Params.Opening
public import Pcs.Whir.Complete.Scheme
public import Pcs.Bridge.StackedWhirCut
public import Pcs.Bridge.StackedWhirRbr
public import Pcs.Bridge.StackedWhirAgrees
public import Pcs.Whir.Sound.DescentT
public import Pcs.Ring.Reduction

public section

/-! # The end theorems of the polynomial commitment scheme

`Pcs.theorems_hold` proves `Pcs.Statement.Theorems` (`Pcs/Statement/Theorems.lean`): the stacked
opening is sound, by the deployed WHIR opening (`Pcs.Whir.Params.stackedOpeningSound_holds`,
`Pcs/Whir/Params/Opening.lean`), and complete
(`Pcs.Whir.Complete.stackedOpeningComplete_holds`, `Pcs/Whir/Complete/Scheme.lean`);
stacked WHIR meets `iop`'s polynomial commitment interface at the deployed threshold, list bound
and descent extractor (`Pcs/Bridge/`: `stackedWhir_sound`, `stackedWhir_whirSound`,
`stackedWhir_complete`), and its extractor agrees with its list decoder on the opening's good runs at every threshold, list bound and extractor meeting pcs's contract (`stackedWhirAgrees_holds`) and it is ready for WHIR's compiler with that extractor (`stackedWhirReady_holds`); its opening cut before the final query is in `Pcs/Bridge/StackedWhirCut.lean`; ring switching is a sound and complete claim
reduction (`Pcs.Ring.ringSwitchSound_holds`, `Pcs.Ring.ringSwitchComplete_holds`,
`Pcs/Ring/Reduction.lean`).
Stacked WHIR is the scheme, and ring switching a claim reduction, of the polynomial commitment
step of the theorem chain (`formal/README.md`). The build fails if its axiom footprint ever grows
beyond Lean's three standard axioms. -/

open Pcs.Whir.Params Pcs.Whir.Sound in
/-- **The end theorems of the polynomial commitment scheme**, `Pcs/Statement/Theorems.lean`. -/
theorem Pcs.theorems_hold : Pcs.Statement.Theorems where
  stackedOpeningSound := Pcs.Whir.Params.stackedOpeningSound_holds
  stackedOpeningComplete := Pcs.Whir.Complete.stackedOpeningComplete_holds
  stackedWhirSound :=
    have hs := stackedOpeningSoundWith_descent newtonNearDecoder
    ⟨thr0Of, listMax₀, descentExt newtonNearDecoder, hs, stackedWhir_sound hs,
      stackedWhir_whirSound hs⟩
  stackedWhirComplete _ _ _ :=
    stackedWhir_complete Pcs.Whir.Complete.stackedOpeningComplete_holds
  ringSwitchSound := Pcs.Ring.ringSwitchSound_holds
  ringSwitchComplete := Pcs.Ring.ringSwitchComplete_holds
  stackedWhirAgrees := Pcs.stackedWhirAgrees_holds
  stackedWhirReady := Pcs.stackedWhirReady_holds

/-- info: 'Pcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pcs.theorems_hold

end
