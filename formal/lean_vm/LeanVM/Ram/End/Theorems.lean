module

public import LeanVM.Ram.End.Extractor
public import LeanVM.Ram.End.Decoder
public import LeanVM.Guest.Batch.Vcv
public import LeanXmss.Vcv
public import Sphincs.Vcv
public import LeanDa.Vcv
public import Statement.Theorems
public import LeanVM.Guest.EndExecGaps
import LeanVM.Ram.End.DecoderObligations
import LeanVM.Protocol.EndToEnd.Complete.Rpm
import LeanVM.Guest.Binding
import LeanVM.Guest.EndExecFinal
import LeanVM.Guest.Batch.End
import LeanVM.Protocol.ExperimentRpm
import XmssSecurity.Correctness
import XmssSecurity.PackedBounds
import XmssSecurity.Natural
import Sphincs.Security
import Sphincs.Natural
import LeanDa.End
import LeanDa.EndRpm

/-!
# The end theorems at the compiled programs

`theorems_hold_of`: `Statement.Theorems` at the compiled extractor and decoder, `compile PE` and
`compile PD`, from their facts (`ExtractorFacts`, `DecoderFacts` for `decode` at the deployed
positions, whose obligations hold: `decoderObligations_hold`) and the stack's
(`StackFacts`), the end statements of the random-permutation model from their VCVio forms
(`Protocol/ExperimentRpm.lean`, `Guest/Batch/End.lean`, the schemes' and LeanDA's).
`LeanVM.theorems_hold` is this at the compiled programs. `LeanVM.theorems_iff_vcv`:
`Statement.Theorems` is equivalent to the end statements in VCVio's model.
-/

namespace LeanVM.Ram.End

open LeanVM.Ram.Lang (MachineProgram)

/-- **Every end theorem** at the compiled extractor `PE` and decoder `PD`, from their facts. -/
public theorem theorems_hold_of {PE PD : MachineProgram} (FE : ExtractorFacts PE)
    (hS : StackFacts)
    (FD : DecoderFacts PD fun t ↦ Guest.End.decode Guest.End.decoderPcs t.memory t.keccakFree) :
    Statement.Theorems (leanVmKnowledgeExtractor := compile PE)
      (guestWitnessDecoder := compile PD) where
  leanVmKnowledgeSoundness :=
    LeanVM.knowledgeSoundness_extractorComputedBy (knowledgeSoundness_of_facts FE hS)
  leanVmCompleteness := LeanVM.completeness_of_vcv LeanVM.completeness_holds_vcv
  guestKnowledgeSoundness := guestKnowledge_of_decode decoderObligations_hold FD
  statementDigestBinds := LeanVM.Guest.Binding.digest_binds
  guestExecutionComplete := LeanVM.Guest.EndExec.guestExecution_complete_holds
  batchingSound := LeanVM.Guest.Batch.batchingSound_holds
  leanXmssCorrect := LeanXmss.Correctness.verify_of_sign
  leanXmssStronglyUnforgeable := XmssSecurity.leanXmss_rpm_security
  leanXmssDirectQuerySecurity := XmssSecurity.packed_direct_selected_bound
  leanSphincsStronglyUnforgeable := Sphincs.leanSphincsStronglyUnforgeable
  leanDaComplete := LeanDa.leanDa_complete
  leanDaPositionBinding := LeanDa.leanDa_positionBinding_rpm
  leanDaMembershipSound := LeanDa.leanDa_membershipSound_rpm

/--
info: 'LeanVM.Ram.End.theorems_hold_of' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms theorems_hold_of

end LeanVM.Ram.End

namespace LeanVM

/-- **The end theorems in VCVio's model**: `Statement.Theorems` holds exactly when its statements
of the random-permutation model, each read over VCVio's oracle computations with its bound in
`ℝ≥0∞` (`*Vcv`), and its other statements do. This bridges the probability model only: the other
statements, and the fields and helpers all of them are written with, are the statement's own,
bridged to the libraries by the ring isomorphisms and lemmas `formal/AGENTS.md` lists. -/
public theorem theorems_iff_vcv (PE PD : CostMachine.Program) :
    Statement.Theorems PE PD ↔
      (LeanVM.KnowledgeSoundnessVcv (LeanVM.extractorComputedByVcv PE) ∧ LeanVM.CompletenessVcv ∧
        LeanVM.Node.GuestKnowledgeSoundness PD ∧ LeanVM.Node.StatementDigestBinds ∧
        LeanVM.Guest.Completeness.GuestExecutionComplete ∧ LeanVM.Guest.Batch.BatchingSoundVcv ∧
        LeanXmss.LeanXmssCorrect ∧ LeanXmss.RandomPermutationModel.LeanXmssStronglyUnforgeableVcv ∧
        LeanXmss.RandomPermutationModel.DirectQuerySecurityVcv ∧
        Sphincs.LeanSphincsStronglyUnforgeableVcv ∧ LeanDa.LeanDaComplete ∧
        LeanDa.LeanDaPositionBindingVcv ∧ LeanDa.LeanDaMembershipSoundVcv) := by
  constructor
  · intro h
    exact ⟨(LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv PE).1
        h.leanVmKnowledgeSoundness,
      LeanVM.completeness_iff_vcv.1 h.leanVmCompleteness, h.guestKnowledgeSoundness,
      h.statementDigestBinds, h.guestExecutionComplete,
      LeanVM.Guest.Batch.batchingSound_iff_vcv.1 h.batchingSound, h.leanXmssCorrect,
      XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv.1 h.leanXmssStronglyUnforgeable,
      XmssSecurity.directQuerySecurity_iff_vcv.1 h.leanXmssDirectQuerySecurity,
      Sphincs.leanSphincsStronglyUnforgeable_iff_vcv.1 h.leanSphincsStronglyUnforgeable,
      h.leanDaComplete, LeanDa.leanDaPositionBinding_iff_vcv.1 h.leanDaPositionBinding,
      LeanDa.leanDaMembershipSound_iff_vcv.1 h.leanDaMembershipSound⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, hxc, h7, hd, h8, h9, h10, h11⟩
    exact ⟨(LeanVM.knowledgeSoundness_extractorComputedBy_iff_vcv PE).2 h1,
      LeanVM.completeness_iff_vcv.2 h2, h3, h4, h5, LeanVM.Guest.Batch.batchingSound_iff_vcv.2 h6,
      hxc, XmssSecurity.leanXmssStronglyUnforgeable_iff_vcv.2 h7,
      XmssSecurity.directQuerySecurity_iff_vcv.2 hd,
      Sphincs.leanSphincsStronglyUnforgeable_iff_vcv.2 h8, h9,
      LeanDa.leanDaPositionBinding_iff_vcv.2 h10, LeanDa.leanDaMembershipSound_iff_vcv.2 h11⟩

/--
info: 'LeanVM.theorems_iff_vcv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms theorems_iff_vcv

end LeanVM
