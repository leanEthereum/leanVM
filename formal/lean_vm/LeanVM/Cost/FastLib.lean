module

public import LeanVM.Cost.CompPolyLib
public import LeanVM.Cost.InitLib
public import LeanVM.Ram.Extractor.Rewrites
public import LeanVM.Guest.Core

/-!
# The fast extractor's data, for the compiler

The encodings of the fast extractor's types (constructors of their data fields), its rewrites
(`Ram/Extractor/Rewrites.lean`), and the measures its well-founded recursions decrease, registered
for the compiler.
-/

namespace LeanVM.Cost.FastLib

open LeanVM.Cost LeanVM.Extraction.Fast LeanVM.Parameters

@[expose] public section

cost_enc LeanVM.Protocol.Compile.Sponge
cost_enc LeanVM.Protocol.Compile.VerifierProgramState
cost_enc LeanVM.Protocol.Verifier.Placement
cost_enc LeanVM.Protocol.Verifier.Form
cost_enc LeanVM.Protocol.Verifier.BusBlock
cost_enc LeanVM.Protocol.Verifier.Layout
cost_enc LeanVM.Parameters.Whir.Level
cost_enc LeanVM.Semantics.Registers
cost_enc LeanVM.Parameters.Opcode
-- the guest's value names, for the guest decoder's readers (a `Seg.i` names its callee by a string)
cost_enc LeanVM.Guest.Core.Seg
cost_enc LeanVM.Guest.Core.V

cost_rewrite LeanVM.Ram.Extractor.decideEqRegisters

cost_rewrite LeanVM.Ram.Extractor.decideIsInK

cost_rewrite LeanVM.Ram.Extractor.decideKeccakCells

cost_rewrite LeanVM.Ram.Extractor.keccakOutputFlagsCases

cost_rewrite LeanVM.Ram.Extractor.kToNatLane

cost_rewrite LeanVM.Ram.Extractor.tablesLength

cost_rewrite LeanVM.Ram.Extractor.tableWidthsLit

cost_rewrite LeanVM.Ram.Extractor.globalColumnBasesLit

cost_rewrite LeanVM.Ram.Extractor.keccakOutputColumnsLit

cost_rewrite LeanVM.Ram.Extractor.columnKappasLit

cost_rewrite LeanVM.Ram.Extractor.keccakSlotOfLit

cost_rewrite LeanVM.Ram.Extractor.opcodeCodeLit

cost_measure searchIn := fun _ _ _ _ _ lo hi ↦ hi - lo

cost_measure mergeNewer := fun _ _ _ a b ↦ a.length + b.length

cost_measure findLane := fun _ _ lo hi ↦ hi - lo

end

end LeanVM.Cost.FastLib
