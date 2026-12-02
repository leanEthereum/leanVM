module

public import Statement.Theorems

/-!
# Corollaries

End statements that follow from `Statement.Theorems`, stated in their composed form: what an
accepted proof of the leanISA guest program establishes (`AggregateSound`), and that the guest's
prover, run on a node's statement and witness an adversary chooses, makes a proof the verifier
accepts (`GuestProverComplete`). `lean_vm` proves
`LeanVM.corollaries_of_theorems`, that `Statement.Theorems` implies `Statement.Corollaries` for the
same extractor and decoder programs, from the fields of `Theorems` alone, and
`LeanVM.corollaries_hold`. A reviewer who trusts `Theorems` need not read this file.
-/

@[expose] public section

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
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

open Classical in
/-- **The outer verifier's acceptance, explained.** In the random-permutation experiment of
`LeanVm.lean`, the adversary, querying `π` and `π⁻¹`, outputs a proof. The event: the verifier
accepts it as a proof of the guest program on the digest, under the deployed IV, of a statement
`statement` whose deferred claim holds of the guest program's bytecode
(`BytecodeClaim.HoldsWithShape`, as the deployed outer verifier checks by recomputing it), and yet
the execution the knowledge extractor `extractor` reads off the adversary's transcript and the
proof does not explain `statement`: no execution is extracted, or the decoder program
`guestWitnessDecoder`, run on it within its budget (`LeanVmGuest.lean`), outputs the encoding of no
decoding that explains `statement` (`ExplainsStatement`). It composes `KnowledgeSoundness`,
`GuestKnowledgeSoundness` and `StatementDigestBinds`; its probability, against the lazily sampled
permutation, is at most `knowledgeSoundnessBound Q`, for `Q` queries to `π`, `π⁻¹`. The digest, the
IV and the collisions are of the deployed Keccak-256. The event is decided classically. -/
def AggregateSound (guestWitnessDecoder : LeanVM.CostMachine.Program)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : RandomPermutationAdversary) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (knowledgeSoundnessExperiment adversary)) (fun outcome ↦
      ∃ statement : NodeStatement,
      outcome.accepted ∧ outcome.program = Guest.guestProgram ∧
      publicInputDigest outcome.input =
        statementDigest (deployedIv Guest.guestProgram) statement ∧
      statement.deferredClaim.HoldsWithShape (bytecodeWords Guest.guestProgram) ∧
      ¬ ∃ execution, ∃ decoding : Decoding,
        extractor outcome.program outcome.input outcome.transcript outcome.proof = some execution ∧
        CostMachine.outputWithin guestWitnessDecoder guestWitnessDecoderSizeBound
          (guestWitnessDecoderBudget execution)
          (CostMachine.encodeGuestWitnessDecoderInput outcome.program execution) =
            some (CostMachine.encode decoding) ∧
        ExplainsStatement statement decoding) ≤
      knowledgeSoundnessBound Q

end LeanVM.Node

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Node

/-- **A guest completeness adversary's choice**: a node's statement and witness, and the
commitment's rate exponent `ρ`. -/
structure GuestChoice where
  /-- The node's statement. -/
  statement : NodeStatement
  /-- Its witness. -/
  witness : NodeWitness
  /-- The commitment's rate exponent. -/
  ρ : Nat

/-- **A guest choice in scope**: a node `GuestExecutionComplete` covers (`NodeRelation` under the
deployed IV, `DeployedLimits`), a valid rate, and no Keccak-256 collision in a child's openings
(`OpeningsCollide`). -/
def GuestChoice.Valid (c : GuestChoice) : Prop :=
  NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) c.statement c.witness ∧
    DeployedLimits c.statement c.witness ∧ 1 ≤ c.ρ ∧ c.ρ ≤ 4 ∧
    ∀ child ∈ c.witness.children, ¬ OpeningsCollide child.proof

/-- **The guest completeness experiment in the random-permutation model**: the adversary's choice,
then the guest's prover (`LeanVM.Guest.guestProve`, `LeanVmGuestProver.lean`: the advice from the
statement and the witness, the executor, then the honest prover, trying `2^35` nonces per proof of
work) on it and the verifier's verdict on its proof of the guest program on the statement's digest
under the deployed IV (`proveAndVerify`), all over the same `π` (`Rpm.queryPermutation`). The
outcome is the choice and the verdict. -/
def guestCompletenessExperiment (adversary : Rpm.RpmComp GuestChoice) :
    Rpm.RpmComp (GuestChoice × Bool) := do
  let c ← adversary
  let accepted ← proveAndVerify Rpm.queryPermutation guestProgram
    (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) c.statement))
    (guestProve Rpm.queryPermutation guestProgram c.statement c.witness c.ρ (2 ^ 35))
  return (c, accepted)

open Classical in
/-- **The guest's prover makes a proof the verifier accepts.** In the random-permutation model, an
adversary of at most `Q` queries to `π` and `π⁻¹` on every path (its coins free) chooses a node's
statement and witness and a rate; against the lazily sampled permutation, the choice is in scope
(`GuestChoice.Valid`) and yet the guest's prover makes no proof, or the verifier rejects it, with
probability at most `completenessBound Q` (`2^-256` for a choice fixed in advance, `Q = 0`). From
`GuestExecutionComplete` and `Completeness`. Being in scope is decided classically. -/
def GuestProverComplete : Prop :=
  ∀ (adversary : Rpm.RpmComp GuestChoice) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (guestCompletenessExperiment adversary))
        (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤
      completenessBound Q

end LeanVM.Guest.Completeness

namespace Statement

/-- **The corollaries**, each following from `Theorems`, for the same extractor and decoder
programs (two parameters of the same type: every use names them). -/
structure Corollaries
    (leanVmKnowledgeExtractor guestWitnessDecoder : LeanVM.CostMachine.Program) : Prop where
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
  model: from `guestExecutionComplete` and `leanVmCompleteness` (`GuestProverComplete`). -/
  guestProverComplete : LeanVM.Guest.Completeness.GuestProverComplete

end Statement

end
