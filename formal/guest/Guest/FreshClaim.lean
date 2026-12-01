/-
  Guest.FreshClaim

  A child the deployed verifier accepts has a true fresh claim.
-/

module

public import Guest.Batch.Def
public import Guest.Start
public import Zkvm.Verifier.Defers

@[expose] public section

/-!
# The fresh claim of an accepted child

A child whose proof the deployed verifier accepts has a true fresh claim
(`freshClaim_holds_of_leanVmVerifier`): the deferring verifier accepts the proof with exactly one
claim, a true one (`verifyDeferred_of_leanVmVerifier`), and on a node `NodeRelation` admits under
the deployed seed, `ChildrenProven` (`childrenProven_of_nodeRelation`) has it accept the proof with
the fresh claim.
-/

namespace LeanVM.Guest.Completeness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest

/-- `NodeRelation`'s third condition: every child is proven. -/
theorem childrenProven_of_nodeRelation {bytecode : List K} {seed : Digest256}
    {statement : NodeStatement} {witness : NodeWitness}
    (h : NodeRelation bytecode seed statement witness) : ChildrenProven bytecode seed witness := by
  unfold NodeRelation at h
  exact h.2.2.1

/-- **A child the deployed verifier accepts has a true fresh claim**, on a node `NodeRelation`
admits under the deployed seed. -/
theorem freshClaim_holds_of_leanVmVerifier {statement : NodeStatement} {witness : NodeWitness}
    (hRelation : NodeRelation (bytecodeWords guestProgram) (deployedSeed guestProgram) statement
      witness)
    {child : Child} (hc : child ∈ witness.children)
    (hAccept : leanVmVerifier (m := Id) keccakF1600 guestProgram
      (PublicInput.ofDigest (statementDigest (deployedSeed guestProgram) child.statement))
        child.proof = true) :
    child.freshClaim.Holds (bytecodeWords guestProgram) := by
  obtain ⟨c, hHolds, -, hUnique⟩ := verifyDeferred_of_leanVmVerifier hAccept
  rw [End.publicDigest_publicInputOf] at hUnique
  rw [hUnique _ (childrenProven_of_nodeRelation hRelation child hc)]
  exact hHolds

end LeanVM.Guest.Completeness

end
