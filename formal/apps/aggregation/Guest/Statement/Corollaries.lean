module

public import Guest.Statement.Theorems
public import Guest.Statement.LeanVmGuestProver
public import Security.LeanVm
public import Theory.Executable.Theorems

/-!
# Corollaries

End statements that follow from leanVM's end theorems (`Zkvm.Statement.Theorems`,
`leanvm/Security/LeanVm.lean`), the executable prover's (`Executable.Statement.Theorems`,
`leanvm/Theory/Executable/Theorems.lean`) and the guest's (`Guest.Statement.Theorems`,
`Theorems.lean`), stated in their composed form: what an accepted proof of the leanISA guest
program establishes (`AggregateSound`), and that the guest's prover makes a proof the verifier
accepts (`GuestProverComplete`, `LeanVmGuestProver.lean`). `apps/aggregation/Guest/Corollaries.lean` proves
`Guest.corollaries_of_theorems`, that the three bundles imply `Guest.Statement.Corollaries` for the
same extractor and decoder programs, from their fields alone, and `apps/aggregation/Guest.lean` proves
`Guest.corollaries_hold`. A reviewer who trusts the three bundles need not read this file.
-/

@[expose] public section

open scoped ENNReal

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **The decoding `decoding` explains the statement `statement`**: it is the deployed IV,
`statement` and a witness holding `statement`; or the decoded IV and statement, with the deployed
IV and `statement`, give a Keccak-256 collision among the candidates. -/
def ExplainsStatement (statement : NodeStatement) (decoding : Decoding) : Prop :=
  (decoding.iv = deployedIv Guest.guestProgram ∧ decoding.statement = statement ∧
      NodeRelation (bytecodeWords Guest.guestProgram) (deployedIv Guest.guestProgram) statement
        decoding.witness) ∨
    ∃ p ∈ collisionCandidates decoding.iv decoding.statement (deployedIv Guest.guestProgram)
      statement, Collides p.1 p.2

open OracleComp OracleSpec in
/-- **The outer verifier's acceptance, explained.** In the random-permutation experiment of
leanVM's argument (`Snark.Argument.knowledgeExperiment` of `leanVmArgument`, `Security/LeanVm.lean`), the
adversary, querying `π` and `π⁻¹`, outputs a statement and a proof. The event: the verifier
accepts it as a proof of the guest program on the digest, under the deployed IV, of a statement
`statement` whose deferred claim holds of the guest program's bytecode
(`BytecodeClaim.HoldsWithShape`, as the deployed outer verifier checks by recomputing it), and yet
the execution the knowledge extractor `extractor` reads off the adversary's transcript and the
proof does not explain `statement`: no execution is extracted, or the decoder program
`guestWitnessDecoder`, run on it within its budget (`LeanVmGuest.lean`), outputs the encoding of no
decoding that explains `statement` (`ExplainsStatement`). It composes `KnowledgeSoundness`,
`GuestKnowledgeSoundness` and `StatementDigestBinds`; its probability is at most
`knowledgeSoundnessBound Q`, for `Q` queries to `π`, `π⁻¹`. The digest, the IV and the
collisions are of the deployed Keccak-256. -/
def AggregateSound (guestWitnessDecoder : Cost.Machine.Program)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : Snark.Adversary leanVmArgument.Statement) (Q : ℕ),
    Common.QueryCostAtMost adversary Common.permutationCallCost Q →
    Pr{let outcome ← leanVmArgument.knowledgeExperiment adversary}[∃ statement : NodeStatement,
      outcome.accepted ∧ outcome.statement.1 = Guest.guestProgram ∧
      publicInputDigest outcome.statement.2 =
        statementDigest (deployedIv Guest.guestProgram) statement ∧
      statement.deferredClaim.HoldsWithShape (bytecodeWords Guest.guestProgram) ∧
      ¬ ∃ execution, ∃ decoding : Decoding,
        extractor outcome.statement outcome.transcript outcome.proof = some execution ∧
        Cost.Machine.outputWithin guestWitnessDecoder guestWitnessDecoderSizeBound
          (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput outcome.statement.1 execution) =
            some (Cost.Machine.encode decoding) ∧
        ExplainsStatement statement decoding] ≤
      knowledgeSoundnessBound Q

end LeanVM.Node

namespace Guest.Statement

/-- **The corollaries**, each following from `Zkvm.Statement.Theorems`,
`Executable.Statement.Theorems` and `Theorems`, for the same extractor and decoder programs (two
parameters of the same type: every use names them). -/
structure Corollaries
    (leanVmKnowledgeExtractor guestWitnessDecoder : Cost.Machine.Program) : Prop where
  /-- An accepted proof of the leanISA guest program on the digest of `s` under the deployed IV,
  `s`'s deferred claim holding, is explained by the execution the extractor program extracts (the
  decoder program outputs, on it, the encoding of that IV, `s` and a witness holding `s`) or by a
  Keccak-256 collision, except with the bound of `leanVmKnowledgeSoundness`: from
  `leanVmKnowledgeSoundness`, `guestKnowledgeSoundness` and `statementDigestBinds`. Claims held
  through children carry no knowledge of their own (`AggregateSound`). -/
  aggregateSound : LeanVM.Node.AggregateSound guestWitnessDecoder
    (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- The guest's prover (`LeanVM.Guest.guestProve`), run on a node's statement and witness and a
  rate that an adversary of at most `Q` queries chooses, makes a proof the verifier rejects, or
  none, on a choice in scope (a node `guestExecutionComplete` covers, no Keccak-256 collision in a
  child's openings), with probability at most `completenessBound Q` in the random-permutation
  model: from `guestExecutionComplete` and `leanVmAdaptiveCompleteness` (`GuestProverComplete`). -/
  guestProverComplete : LeanVM.Guest.Completeness.GuestProverComplete

end Guest.Statement

end
