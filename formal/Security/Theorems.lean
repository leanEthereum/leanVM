module

public import Security.LeanVmCompleteness
public import Security.GuestCompleteness
public import Security.LeanPcsSoundness
public import Security.LeanPcsZeroKnowledge

/-!
# The theorems

Every end statement of the repository, one field of `Theorems` or of `LeanPcsTheorems` each,
defined in the file named beside it. `Proofs/lean_vm/LeanVM.lean` proves `Theorems` for its
compiled programs (`LeanVM.theorems_hold`) and `LeanPcsTheorems` for leanPCS's extractor and
simulator (`LeanPcs.theorems_hold`), each with Lean's three axioms.
-/

@[expose] public section

namespace Security

/-- **The end theorems**, for the extractor program and the guest decoder program, two cost-machine
programs (`CostMachine.lean`) of the same type, so every use names them. -/
structure Theorems
    (leanVmKnowledgeExtractor guestWitnessDecoder : LeanVM.CostMachine.Program) : Prop where
  /-- leanVM is knowledge sound for the extractor the program computes (`LeanVmSoundness.lean`). -/
  leanVmKnowledgeSoundness : LeanVM.KnowledgeSoundness
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- leanVM is complete for its honest prover, `LeanVM.Prover.prove`, on a statement, execution and
  rate an adversary querying `π` and `π⁻¹` chooses (`LeanVmCompleteness.lean`). -/
  leanVmCompleteness : LeanVM.Completeness

  /-- Every valid execution of the guest program decodes, by the decoder program, to an IV, a
  statement whose digest is the public input, and a witness holding it (`GuestSoundness.lean`). -/
  guestKnowledgeSoundness : LeanVM.Node.GuestKnowledgeSoundness guestWitnessDecoder
  /-- A statement's digest binds the IV and the statement, up to a Keccak-256 collision
  (`GuestSoundness.lean`). -/
  statementDigestBinds : LeanVM.Node.StatementDigestBinds
  /-- The executor runs the guest program to a valid execution on every node within the deployed
  limits (`GuestCompleteness.lean`). -/
  guestExecutionComplete : LeanVM.Guest.Completeness.GuestExecutionComplete
  /-- The batching of `NodeRelation`, over the model's `π`, is sound (`GuestSoundness.lean`). -/
  batchingSound : LeanVM.Guest.Batch.BatchingSound

/-- **leanPCS's end theorems**, for its commitment extractor and its zero-knowledge simulator, two
Lean functions, not cost-machine programs. -/
structure LeanPcsTheorems (extractor : LeanPcs.CommitmentExtractor)
    (simulator : LeanPcs.Simulator) : Prop where
  /-- The commitment binds the words the extractor reads from the commit log
  (`LeanPcsSoundness.lean`). -/
  extraction : LeanPcs.Extraction extractor
  /-- The honest prover's openings are accepted (`LeanPcsCompleteness.lean`). -/
  completeness : LeanPcs.Completeness
  /-- In the zero-knowledge layout, the honest prover's opening at a point that hides the data
  is made and accepted, and claims the value of the data (`LeanPcsCompleteness.lean`). -/
  zkCompleteness : LeanPcs.ZkCompleteness
  /-- In the zero-knowledge layout, the honest prover's commitment and opening are simulated
  from the data's size, the point and the claim's value (`LeanPcsZeroKnowledge.lean`). -/
  zeroKnowledge : LeanPcs.ZeroKnowledge simulator

end Security

end
