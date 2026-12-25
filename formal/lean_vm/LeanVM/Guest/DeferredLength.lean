module

public import Statement.LeanVmGuest
import LeanVM.Guest.EndExecYShape

/-!
# Deferred verification at a fixed IV

At a fixed IV, the Lean deferring verifier and `NodeRelation` depend on the bytecode only
through its length.
-/

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Semantics

public section

/-- In a lawful monad, the Lean deferring interpretation depends on the bytecode only through
its length when the permutation, IV, public input, claim and proof are fixed. -/
theorem verifyDeferredWith_eq_of_length {m : Type → Type} [Monad m] [LawfulMonad m]
    (permutation : KeccakState → m KeccakState) {bytecode alternate : List K}
    (h : bytecode.length = alternate.length) (iv input : Digest256)
    (claim : BytecodeClaim) (proof : Proof) :
    verifyDeferredWith permutation bytecode iv input claim proof =
      verifyDeferredWith permutation alternate iv input claim proof := by
  unfold verifyDeferredWith
  have run_eq (seed : KeccakState) :
      runProof permutation (verifyExecution (claimedBytecodeValue claim) bytecode input) seed proof =
        runProof permutation (verifyExecution (claimedBytecodeValue claim) alternate input)
          seed proof := by
    rw [runProof_eq_runProofBool, runProof_eq_runProofBool]
    change runProofBool permutation (deferringVerifierProgram claim bytecode input) seed proof =
      runProofBool permutation (deferringVerifierProgram claim alternate input) seed proof
    rw [Guest.EndExec.deferring_len h]
  simp only [run_eq]

/-- The Lean `Id` interpreter with `keccakF1600` depends on the bytecode only through its length
when the IV, public input, claim and proof are fixed. -/
theorem verifyDeferred_eq_of_length {bytecode alternate : List K}
    (h : bytecode.length = alternate.length) (iv input : Digest256)
    (claim : BytecodeClaim) (proof : Proof) :
    verifyDeferred bytecode iv input claim proof = verifyDeferred alternate iv input claim proof := by
  unfold verifyDeferred
  rw [verifyDeferredWith_eq_of_length _ h]

end

end LeanVM.Protocol.Verifier

namespace LeanVM.Node

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier

/-- For the same IV, statement and witness, replacing the bytecode by another of the same
length preserves the node relation, including child checks and zero-point or batching obligations. -/
public theorem nodeRelation_congr_length {bytecode alternate : List K}
    (h : bytecode.length = alternate.length) (iv : Digest256)
    (statement : NodeStatement) (witness : NodeWitness) :
    NodeRelation bytecode iv statement witness ↔ NodeRelation alternate iv statement witness := by
  unfold NodeRelation ChildrenProven DeferredClaimBatched BytecodeClaim.HasZeroPoint
  simp only [verifyDeferred_eq_of_length h, h]

end LeanVM.Node
