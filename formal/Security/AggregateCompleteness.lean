module

public import Security.GuestSoundness
public import Security.LeanVmCompleteness
public import Spec.Aggregate.Prover

/-!
# Aggregation: completeness

Aggregation's completeness in the random-permutation model (`Probability.lean`): on a valid request
(`Request.Valid`), `aggregate` (`Spec/Aggregate/Prover.lean`) makes an aggregate proof the
aggregate verifier accepts (`AggregateCompleteness`). The soundness side is
`AggregateSoundness.lean`.
-/

@[expose] public section

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Node

/-- **A valid request**: what a caller of `aggregate` must ensure, all with Keccak-f itself, not
the model's `π`. -/
structure Request.Valid (request : Request) : Prop where
  /-- The inverse rate's log is `1` to `4`. -/
  rate : 1 ≤ request.logInvRate ∧ request.logInvRate ≤ 4
  /-- At most `maxRecursions` children: the batching's limit, which `budget` does not imply. -/
  recursions : request.children.length ≤ Guest.Batch.maxRecursions
  /-- The aggregate verifier accepts every child. -/
  children : ∀ claims proof, (claims, proof) ∈ request.children → proof.verify claims
  /-- The raw leanXMSS signatures the node proves verify: of several on one claim, the first given
  (`Request.xmssSignatures`). -/
  xmss : request.xmssSignatures.all fun ((key, message), signature) ↦
    LeanXmss.verify key message signature
  /-- Likewise the raw leanSPHINCS signatures. -/
  sphincs : request.sphincsSignatures.all fun ((key, message), signature) ↦
    Sphincs.verify key message signature
  /-- Every raw leanPCS opening proof is accepted. -/
  leanPcs : request.rawLeanPcs.all fun opened ↦ LeanPcs.verify opened.claim opened.openingProof
  /-- The blob matrix opens its commitment at its membership challenge: rows of `2 ^ LeanDa.logM`
  symbols that pass LeanDA's membership test, as the rows of encoded blobs are meant to (LeanDA's
  encoding is not specified here). -/
  blobs : ∀ matrix ∈ request.blobs,
    matrix.witness.Opens matrix.commitment (LeanDa.membershipChallenge matrix.commitment)
  /-- The node is within the size budget, so its raw leanPCS statement has at most
  `LeanPcs.maxClaimsPerStatement` claims. -/
  budget : request.weight ≤ nodeBudget
  /-- The requested claims are sorted and held, their DA root one the node may publish. -/
  output : ∀ claims ∈ request.output, claims.Sorted ∧ claims.xmss ⊆ request.held.xmss ∧
    claims.sphincs ⊆ request.held.sphincs ∧ claims.leanPcs ⊆ request.held.leanPcs ∧
      claims.daCommitment ∈ request.daRoots

/-- **The aggregation's completeness experiment in the random-permutation model**: the adversary's
request, `aggregate` on it (`aggregateWith`) and the aggregate verifier's verdict on its proof
for the claims the request publishes (`Request.claims`, the claims `aggregate` returns). The proof
is made and verified over the model's `π` (`Rpm.queryPermutation`). The node (`assemble`: the
children's replay, the batching, the digests) and the guest's run are over Keccak-f itself. The
outcome is the request and the verdict. -/
def aggregateCompletenessExperiment (adversary : Rpm.Comp Request) :
    Rpm.Comp (Request × Bool) := do
  let request ← adversary
  let some (_, proof) ← aggregateWith Rpm.queryPermutation request
    | return (request, false)
  return (request, ← proof.verifyWith Rpm.queryPermutation request.claims)

/-- **The aggregate verifier accepts what `aggregate` makes.** In the random-permutation model, an
adversary of at most `Q` queries to `π` and `π⁻¹` on every path (its coins free) chooses a request.
Against the lazily sampled permutation, the request is valid (`Request.Valid`) and yet `aggregate`
makes no proof, or one the aggregate verifier rejects for the request's claims, with probability at
most `completenessBound Q` (`2^-256` for a request fixed in advance, `Q = 0`). A proof made here
verifies over `π`, so it is not a valid child of a further request: the statement is of one
aggregation step. -/
def AggregateCompleteness : Prop :=
  ∀ (adversary : Rpm.Comp Request) (Q : Nat), adversary.QueryCostAtMost Rpm.permutationCallCost Q →
    Rpm.Pr (Rpm.run (aggregateCompletenessExperiment adversary))
      (fun (request, accepted) ↦ request.Valid ∧ accepted = false) ≤ completenessBound Q

end LeanVM.Aggregate

end
