module

public import Isa
public import Zkvm.Statement.Theorems
public import Zkvm.EndToEnd.LeanVM
public import Zkvm.EndToEnd.LeanVMRpm
public import Zkvm.EndToEnd.Complete.Rpm
public import Zkvm.Verifier.Defers
public import Zkvm.Prover.ExecuteCompleteX
public import Zkvm.FiatShamir.WithHash
public import Zkvm.Cost.End.ExtractorFacts
public import Zkvm.Wire.OneEncoding
public import Zkvm.Wire.Honest

public section

/-! # The end theorems of leanVM

`Zkvm.theorems_hold` proves `Zkvm.Statement.Theorems` (`Zkvm/Statement/Theorems.lean`) at the
compiled extractor program `LeanVM.CostMachine.knowledgeExtractorProgram`, from its facts
(`Cost/End/ExtractorFacts.lean`) by `Zkvm.theorems_hold_of`. The build pins their axioms; CI's
axiom check (`tools/axiom-footprint.sh`, `check-all.sh`) also checks the theorems
`guest/axiom-pins.txt` lists. -/

/-- **leanVM's end theorems** at the compiled extractor `PE`, from its facts and the stack's
(`StackFacts`). -/
theorem Zkvm.theorems_hold_of {PE : LeanVM.Ram.Lang.MachineProgram}
    (FE : LeanVM.Ram.End.ExtractorFacts PE) (hS : LeanVM.Ram.End.StackFacts) :
    Zkvm.Statement.Theorems (leanVmKnowledgeExtractor := LeanVM.Ram.compile PE) where
  leanVmKnowledgeSoundness := LeanVM.Ram.End.knowledgeSoundness_of_facts FE hS
  leanVmCompleteness := LeanVM.completeness_holds

/-- info: 'Zkvm.theorems_hold_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Zkvm.theorems_hold_of

/-- **leanVM's end theorems**, `Zkvm/Statement/Theorems.lean`, at the compiled extractor
`LeanVM.CostMachine.knowledgeExtractorProgram`, a program of the statement's machine
(`Ram.compile`). -/
theorem Zkvm.theorems_hold :
    Zkvm.Statement.Theorems
      (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram) :=
  Zkvm.theorems_hold_of LeanVM.Ram.End.extractorFacts LeanVM.Ram.End.stackFacts

/-- info: 'Zkvm.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Zkvm.theorems_hold

end
