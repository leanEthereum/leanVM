module

public import Aggregation.Statement.LeanVmGuestCompleteness

/-!
# The theorems of `aggregation`

The guest program's end statements, one field of `Theorems` each, defined in the file named beside
it, for the guest decoder program. `aggregation/Aggregation.lean` proves `Theorems` for the
compiled decoder (`Aggregation.theorems_hold`) with Lean's three axioms. `Corollaries.lean`
composes them with leanVM's (`Snark/Statement/Theorems.lean`). `statement.tex` states each in
mathematics, with what it does not give.
-/

@[expose] public section

namespace Aggregation.Statement

/-- **The end theorems of the guest program**, for the guest decoder program, a cost-machine program
(`Snark/Statement/CostMachine.lean`), named at every use. -/
structure Theorems (guestWitnessDecoder : LeanVM.Cost.MachineProgram) : Prop where
  /-- Every valid execution of the guest program decodes, by the decoder program, to a seed, a
  statement whose digest is the public input, and a witness holding it (`LeanVmGuest.lean`). -/
  guestKnowledgeSoundness : LeanVM.Node.GuestKnowledgeSoundness guestWitnessDecoder
  /-- A statement's digest binds the seed and the statement, up to a Keccak-256 collision
  (`LeanVmGuest.lean`). -/
  statementDigestBinds : LeanVM.Node.StatementDigestBinds
  /-- The executor runs the guest program to a valid execution on every node within the deployed
  limits, or a child's proof exhibits a Keccak-256 collision (`LeanVmGuestCompleteness.lean`). -/
  guestExecutionComplete : LeanVM.Guest.Completeness.GuestExecutionComplete
  /-- The batching of `NodeRelation`, over the model's `π`, is sound (`LeanVmGuest.lean`). -/
  batchingSound : LeanVM.Guest.Batch.BatchingSound

end Aggregation.Statement

end
