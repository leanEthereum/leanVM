module

public import Security.GuestSoundness
public import Spec.Guest.Prover

/-!
# The leanISA guest program: completeness

The guest program's completeness on the nodes within the deployed limits (`DeployedLimits`) whose
children the verifier accepts, its execution made from the statement and the witness
(`GuestExecutionComplete`). The soundness side is `GuestSoundness.lean`.
-/

@[expose] public section

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-! ## The deployed limits -/

/-- **The deployed limits**: the node's size budget (`nodeWeight`), which `aggregate` enforces,
within which its run fits `2^30` committed words. `NodeRelation` gives the others: at most
`maxRecursions` children (`batch`), a child's stack log at most `30` and rate in `[1, 4]`
(`readAnnouncedSizes`), a blob matrix of at most `LeanDa.maxRows` rows (`MatrixWitness.Opens`), the
declared claims at most the claims held (`SignatureClaimsHeld`), and the declared leanPCS
statements at most those held (`LeanPcsStatementsHeld`). The budget admits at most
`LeanPcs.maxClaimsPerStatement` raw leanPCS claims (`rawLeanPcsWeight`). -/
structure DeployedLimits (statement : NodeStatement) (witness : NodeWitness) : Prop where
  withinBudget :
    nodeWeight witness.children.length ((witness.daMatrix.map fun p ↦ p.2.rows.length).getD 0)
      witness.xmssSignatures.length witness.sphincsSignatures.length
      witness.leanPcsClaims.length
      (witness.children.map fun child ↦
        child.statement.claims.xmss.length + child.statement.claims.sphincs.length +
          child.statement.claims.leanPcs.length).sum ≤ nodeBudget

/-! ## The guest program's completeness -/

namespace Completeness

/-- **The guest's execution, made from the statement and the witness, on every node within the
deployed limits**: for every statement and witness with `NodeRelation` under the deployed IV (so the
deferring verifier accepts every child's proof), within the deployed limits (`DeployedLimits`), the
executor's run of the guest program on the advice made from the statement and the witness
(`LeanVM.Guest.guestExecution`, `Spec/Guest/Prover.lean`) returns a valid execution of the guest
program on the statement's digest, of committed size at most `2^30`, the sizes the honest prover
proves. Proved by `LeanVM.Guest.EndExec.guestExecution_complete_holds`. -/
def GuestExecutionComplete : Prop :=
  ∀ (statement : NodeStatement) (witness : NodeWitness),
    NodeRelation (bytecodeWords guestProgram) (deployedIv guestProgram) statement witness →
    DeployedLimits statement witness →
    ∃ execution : Execution guestProgram,
      guestExecution guestProgram statement witness = .ok execution ∧
      ValidExecution guestProgram
        (PublicInput.ofDigest (statementDigest (deployedIv guestProgram) statement)) execution ∧
      execution.committedSize ≤ 2 ^ 30

end Completeness

end LeanVM.Guest

end
