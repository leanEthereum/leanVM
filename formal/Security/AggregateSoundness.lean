module

public import Security.GuestSoundness
public import Spec.Aggregate.Verifier

/-!
# Aggregation: knowledge soundness

What the aggregate verifier's acceptance establishes (`AggregateProof.verifyWith`,
`Spec/Aggregate/Verifier.lean`) in the random-permutation model (`Probability.lean`):
`AggregateKnowledgeSoundness`. It imports no honest prover. The completeness side is
`AggregateCompleteness.lean`.
-/

@[expose] public section

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-- **The decoding `decoding` explains the statement `statement`**: it is the deployed IV,
`statement` and a witness holding `statement`; or the decoded IV and statement, with the deployed
IV and `statement`, give a Keccak-256 collision among the candidates. -/
def ExplainsStatement (statement : NodeStatement) (decoding : Decoding) : Prop :=
  (decoding.iv = deployedIv Guest.guestProgram ∧ decoding.statement = statement ∧
      NodeRelation guestBytecode (deployedIv Guest.guestProgram) statement decoding.witness) ∨
    ∃ p ∈ collisionCandidates decoding.iv decoding.statement (deployedIv Guest.guestProgram)
      statement, Collides p.1 p.2

/-- **The aggregation's knowledge-soundness experiment in the random-permutation model**: the
adversary, each of its queries recorded (`Rpm.recordQuery`) from an empty transcript, outputs
claims and an aggregate proof, then the aggregate verifier runs over `π` (`Rpm.queryPermutation`)
on them. The outcome is the claims, the proof, the transcript and the verdict. -/
def aggregateKnowledgeSoundnessExperiment
    (adversary : Rpm.Comp (AggregateClaims × AggregateProof)) :
    Rpm.Comp (AggregateClaims × AggregateProof × Rpm.Log × Bool) := do
  let ((claims, proof), transcript) ← (adversary.interp Rpm.recordQuery).run []
  return (claims, proof, transcript, ← proof.verifyWith Rpm.queryPermutation claims)

/-- **The aggregate verifier's acceptance, explained.** In the random-permutation model, an
adversary of at most `Q` queries to `π` and `π⁻¹` on every path (its coins free) outputs claims and
an aggregate proof. Against the lazily sampled permutation, the aggregate verifier accepts them and
yet the proof's statement (`statement`) is not explained, with probability at most
`knowledgeSoundnessBound Q`. Explained: the knowledge extractor `extractor` reads an execution of
the guest program off the adversary's transcript and the VM proof, and on it the decoder program
`guestWitnessDecoder`, within its budget (`guestWitnessDecoderBudget`), outputs the encoding of a
decoding that explains the statement (`ExplainsStatement`).

It composes `KnowledgeSoundness`, `GuestKnowledgeSoundness` and `StatementDigestBinds`, which give
the same of every statement the VM proof is accepted for: the verifier's other checks (the sorted
lists, the deferred claim) only narrow the event. The claims' DA root is held as its digest
(`AggregateClaims.nodeClaims`): the witness opens a DA claim of that digest, or a child carries it,
or it is zero (`DaDigestHeld`). The witness's children are proofs the deferring verifier accepts
over Keccak-f, so the claims held through them carry no knowledge of their own: the statement is of
one aggregation step. The digest, the IV and the collisions are of the deployed Keccak-256. -/
def AggregateKnowledgeSoundness (guestWitnessDecoder : CostMachine.Program)
    (extractor : StraightLineExtractor) : Prop :=
  ∀ (adversary : Rpm.Comp (AggregateClaims × AggregateProof)) (Q : Nat),
    adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (aggregateKnowledgeSoundnessExperiment adversary))
      (fun (claims, proof, transcript, accepted) ↦ accepted ∧
        ¬ ∃ (execution : Execution Guest.guestProgram) (decoding : Decoding),
          extractor Guest.guestProgram
              (.ofDigest (statementDigest (deployedIv Guest.guestProgram) (statement claims proof)))
              transcript proof.proof = some execution ∧
            CostMachine.output guestWitnessDecoder (guestWitnessDecoderBudget execution)
                (CostMachine.encodeGuestWitnessDecoderInput Guest.guestProgram execution) =
              some (CostMachine.encode decoding) ∧
            ExplainsStatement (statement claims proof) decoding) ≤
      knowledgeSoundnessBound Q

end LeanVM.Aggregate

end
