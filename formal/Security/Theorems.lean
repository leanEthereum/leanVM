module

public import Security.LeanVmCompleteness
public import Security.GuestCompleteness
public import Security.AggregateSoundness
public import Security.AggregateCompleteness

/-!
# The theorems

Every end statement of the repository, one field of `Theorems` each, defined in the file named
beside it. `Proofs/lean_vm/LeanVM.lean` proves `Theorems` for its compiled programs
(`LeanVM.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Security

/-- **The end theorems**, for the extractor program and the guest decoder program, two cost-machine
programs (`CostMachine.lean`) of the same type, so every use names them. -/
structure Theorems
    (leanVmKnowledgeExtractor guestWitnessDecoder : LeanVM.CostMachine.Program) : Prop where
  -- leanVM

  /-- leanVM is knowledge sound for the extractor the program computes (`LeanVmSoundness.lean`). -/
  leanVmKnowledgeSoundness : LeanVM.KnowledgeSoundness
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- leanVM is complete for its honest prover, `LeanVM.Prover.prove`, on a statement, execution and
  rate an adversary querying `π` and `π⁻¹` chooses (`LeanVmCompleteness.lean`). -/
  leanVmCompleteness : LeanVM.Completeness

  -- The guest program

  /-- Every valid execution of the guest program decodes, by the decoder program, to an IV, a
  statement whose digest is the public input, and a witness holding it (`GuestSoundness.lean`). -/
  guestKnowledgeSoundness : LeanVM.Node.GuestKnowledgeSoundness guestWitnessDecoder
  /-- The executor runs the guest program to a valid execution on every node of `NodeRelation` within
  the deployed limits (`GuestCompleteness.lean`). -/
  guestCompleteness : LeanVM.Guest.Completeness.GuestCompleteness

  -- The statement's digest and the batching

  /-- A statement's digest binds the IV and the statement, up to a Keccak-256 collision
  (`GuestSoundness.lean`). -/
  statementDigestBinds : LeanVM.Node.StatementDigestBinds
  /-- The batching of `NodeRelation`, over the model's `π`, is sound (`GuestSoundness.lean`). -/
  batchingSound : LeanVM.Guest.Batch.BatchingSound

  -- One aggregation step

  /-- A proof the aggregate verifier accepts is explained by the execution the extractor program
  extracts (the decoder program outputs, on it, a witness holding the proof's statement) or by a
  Keccak-256 collision, except with `leanVmKnowledgeSoundness`'s bound
  (`AggregateSoundness.lean`). It follows from `leanVmKnowledgeSoundness`, `guestKnowledgeSoundness`
  and `statementDigestBinds`. Claims held through children carry no knowledge of their own. -/
  aggregateKnowledgeSoundness : LeanVM.Aggregate.AggregateKnowledgeSoundness guestWitnessDecoder
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- `aggregate`, on a valid request an adversary querying `π` and `π⁻¹` chooses, makes an
  aggregate proof the aggregate verifier accepts for the request's claims, except with
  `leanVmCompleteness`'s bound (`AggregateCompleteness.lean`): `assemble` builds a node of
  `NodeRelation`, the guest runs it (`guestCompleteness`) and the prover proves the run
  (`leanVmCompleteness`). -/
  aggregateCompleteness : LeanVM.Aggregate.AggregateCompleteness

end Security

end
