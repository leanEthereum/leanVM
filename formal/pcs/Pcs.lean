module

public import Pcs.Statement.Theorems
public import Pcs.Whir.Params.Opening
public import Pcs.Whir.Complete.Scheme

public section

/-! # The end theorems of the polynomial commitment scheme

`Pcs.theorems_hold` proves `Pcs.Statement.Theorems` (`Pcs/Statement/Theorems.lean`): the stacked
opening is sound, by the deployed WHIR opening (`LeanVM.Protocol.Whir.Params.stackedOpeningSound_holds`,
`Pcs/Whir/Params/Opening.lean`), and complete
(`LeanVM.Protocol.Whir.Complete.stackedOpeningComplete_holds`, `Pcs/Whir/Complete/Scheme.lean`).
The build fails if its axiom footprint ever grows beyond Lean's three standard axioms. -/

/-- **The end theorems of the polynomial commitment scheme**, `Pcs/Statement/Theorems.lean`. -/
theorem Pcs.theorems_hold : Pcs.Statement.Theorems where
  stackedOpeningSound := LeanVM.Protocol.Whir.Params.stackedOpeningSound_holds
  stackedOpeningComplete := LeanVM.Protocol.Whir.Complete.stackedOpeningComplete_holds

/-- info: 'Pcs.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pcs.theorems_hold

end
