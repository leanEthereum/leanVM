module

public import LeanVM.Protocol.LeanVM
public import LeanVM.Protocol.LeanVMRpm
public import LeanVM.Guest.Batch.Children
public import LeanVM.Guest.Batch.Rpm
public import LeanVM.Guest.Batch.Transcript
public import LeanVM.Guest.Batch.End
public import LeanVM.Protocol.ExperimentRpm
public import LeanVM.Guest.EndRpm
public import LeanVM.Prover.EndChild
public import LeanVM.Protocol.Verifier.Defers
public import LeanVM.Prover.ExecuteSound
public import LeanVM.Prover.ExecuteComplete
public import LeanVM.Prover.ExecuteCompleteX
public import LeanVM.Guest.HonestChildren
public import LeanVM.Guest.EndExecHonest
public import LeanVM.Guest.EndExecFinal
public import LeanVM.Guest.CoreMode.Fam.RefValid
public import LeanVM.Guest.CoreMode.Fam.RefAlign
public import LeanVM.Guest.B1.Digest.StatementKeccak
public import LeanVM.Guest.CoreMode.Fam.RefKeccakShapes
public import LeanVM.Guest.CoreMode.Fam.RefTable
public import LeanVM.Guest.CoreMode.Fam.RefRetok
public import LeanVM.Guest.B1.Fs.SpecWords
public import LeanVM.Guest.B1.Digest.ClaimLastTok
public import LeanVM.Guest.B1.Digest.AnyLastTok
public import LeanVM.Guest.B1.Digest.MonoLastTok
public import LeanVM.Guest.B1.Digest.ChildAnyKeccak
public import LeanVM.Guest.B1.Digest.ChildMonoKeccak
public import LeanVM.Guest.B1.Fs.MessageKeccak
public import LeanVM.Guest.B1.Fs.TailRoundKeccak
public import LeanVM.Guest.B1.Whir.LevelPositionsKeccak
public import LeanVM.Guest.B1.Merkle.CapKeccak
public import LeanVM.Guest.B1.Opening.Level0Keccak
public import LeanVM.Guest.B1.Opening.OqKeccak
public import LeanVM.Guest.B1.Tables.VtKeccak
public import LeanVM.Guest.B1.Gkr.GkrKeccak
public import LeanVM.Guest.B1.Gkr.VbgKeccak
public import LeanVM.Guest.B1.Sumcheck.BatchKeccak
public import LeanVM.Guest.B1.Shift.ShiftKeccak
public import LeanVM.Guest.B1.KeccakGkr.LayerKeccak
public import LeanVM.Guest.B1.KeccakGkr.VkKeccak
public import LeanVM.Guest.B1.VerifySub.SubKeccak
public import LeanVM.Guest.B1.Da.DvAtKeccak
public import LeanVM.Guest.B1.Da.LevelsKeccak
public import LeanVM.Guest.B1.Main.MainKeccak
public import LeanVM.Guest.B1.Main.AggKeccak
public import LeanVM.Guest.B1.Main.AggLoopK
public import LeanVM.Guest.B1.Sig.SpLayerKeccak
public import LeanVM.Guest.B1.Sig.XmssKeccak
public import LeanVM.Guest.B1.Sig.SphincsKeccak
public import LeanVM.Guest.B1.Sig.DecoderObl
public import LeanVM.Guest.B1.Sig.SphincsObl
public import XmssSecurity.EndRpm
public import Sphincs.Security
public import LeanDa.End
public import Statement.Theorems
public import Statement.Corollaries
public import LeanVM.Corollaries
public import LeanVM.Protocol.WithHash
public import LeanVM.Guest.WithHash
public import LeanVM.Ram.End.ExtractorFacts
public import LeanVM.Ram.End.DecoderFacts
public import LeanVM.Ram.End.DecoderObligations
public import LeanVM.Ram.End.Theorems
public import LeanVM.Guest.CoreMode.HeapLocSound
public import LeanVM.Guest.CoreMode.HeapLocLoop

public section

/-! # The end theorems of leanVM

`LeanVM.theorems_hold` proves `Statement.Theorems` (`Statement/Theorems.lean`) at
the compiled extractor and decoder programs, and `LeanVM.corollaries_hold` proves
`Statement.Corollaries` from it (`LeanVM.corollaries_of_theorems`, `LeanVM/Corollaries.lean`);
`LeanVM.theorems_iff_vcv` and `LeanVM.corollaries_iff_vcv` state both equivalent to their
forms in VCVio's model. The build pins their axioms (here, and `theorems_iff_vcv`'s in
`Ram/End/Theorems.lean`); CI's axiom check (`tools/axiom-footprint.sh`, `check-all.sh`) also
checks the `lean_vm` theorems `axiom-pins.txt` lists. -/

/-- **Every end theorem**, `Statement/Theorems.lean`, at the compiled extractor
`LeanVM.CostMachine.knowledgeExtractorProgram` and decoder `LeanVM.CostMachine.guestWitnessDecoderProgram`,
programs of the statement's machine (`Ram.compile`): from their facts
(`Ram/End/ExtractorFacts.lean`, `Ram/End/DecoderFacts.lean`, the decoder's obligations
`Ram/End/DecoderObligations.lean`) by `Ram.End.theorems_hold_of`, given that every node within
the budget has a reference run (`Guest.EndExec.RefRunExists`, not yet proved: `formal/LIMITATIONS.md`). -/
theorem LeanVM.theorems_hold (hT : LeanVM.Guest.EndExec.RefRunExists) :
    Statement.Theorems (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  LeanVM.Ram.End.theorems_hold_of LeanVM.Ram.End.extractorFacts LeanVM.Ram.End.stackFacts
    (LeanVM.Ram.End.decoderFacts LeanVM.Ram.End.decoderObligations_hold) hT

/-- info: 'LeanVM.theorems_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.theorems_hold

/-- **Every corollary**, `Statement/Corollaries.lean`, for the compiled extractor and decoder
programs, given `Guest.EndExec.RefRunExists`. -/
theorem LeanVM.corollaries_hold (hT : LeanVM.Guest.EndExec.RefRunExists) :
    Statement.Corollaries (leanVmKnowledgeExtractor := LeanVM.CostMachine.knowledgeExtractorProgram)
      (guestWitnessDecoder := LeanVM.CostMachine.guestWitnessDecoderProgram) :=
  LeanVM.corollaries_of_theorems (LeanVM.theorems_hold hT)

/-- info: 'LeanVM.corollaries_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.corollaries_hold

/--
info: 'LeanVM.corollaries_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms LeanVM.corollaries_iff_vcv

end
