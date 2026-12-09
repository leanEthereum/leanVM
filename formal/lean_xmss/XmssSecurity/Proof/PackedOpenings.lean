module

public import XmssSecurity.Proof.PackedChainGame

/-!
# Key generation and signing with packed chain openings

Once the chain answers are installed, computing a subtree only requires its endpoints
and the leaf and node hash queries. The chain prefixes can be recovered at any signed digit.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec LeanXmss.ProgrammedChains LeanXmss.VerifierWitness
open HashSig.OverPermutation
set_option backward.isDefEq.respectTransparency false

/-- The same model tree recurrence as key generation, with each leaf supplied its chain endpoints. -/
def endpointNode (p : PublicParameter) (ends : Ends) : Nat → MerkleNode → OracleComp HashSpec Digest
  | 0, j => Concrete.leafHash p j (ends j)
  | h + 1, j => do
      let l ← endpointNode p ends h (Concrete.childNode j false)
      let r ← endpointNode p ends h (Concrete.childNode j true)
      if ok : h < treeHeight then Concrete.nodeHash p ⟨h,ok⟩ j l r else pure 0

private theorem sequence_pure {α : Type} {n : Nat} (v : Fin n → α) :
    sequenceFin (fun i => pure (v i) : Fin n → OracleComp HashSpec α) = pure v := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Common.sequenceFin_succ, pure_bind, ih, pure_bind]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

/-- The packed model's queried chain prefix returns the opening at precisely its signed digit. -/
theorem installed_chainWalk (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (k : LeafIndex) (i : ChainIndex) (d : Digit) :
    simulateQ (installed p u ends high) (Concrete.chainWalk (m := OracleComp HashSpec) p k i 0 d.val (u (k,i,⟨0,by decide⟩))) =
      pure (opening u ends k i d) := by
  rw [← chainWalk_eq]
  exact chain_opening p u ends high k i d

/-- Key generation at every level uses only public endpoints and the ordinary backing hash. -/
theorem installed_treeNode (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (h : Nat) (j : MerkleNode) :
    simulateQ (installed p u ends high)
      (Concrete.treeNode (m := OracleComp HashSpec) p (fun k i => u (k,i,⟨0,by decide⟩)) h j) = endpointNode p ends h j := by
  induction h generalizing j with
  | zero =>
    rw [Concrete.treeNode_zero_eq, Concrete.leafAt, Concrete.oneTimePublicKey, simulateQ_bind,
      ← sequenceFin_eq, LeanXmss.simulateQ_sequenceFin]
    have e := funext fun i => installed_chainWalk p u ends high j i (⟨3,by decide⟩ : Digit)
    change (sequenceFin _ >>= _) = _
    rw [show (fun i => simulateQ (installed p u ends high)
          (Concrete.chainWalk (m := OracleComp HashSpec) p j i 0 (chainLength - 1) (u (j,i,⟨0,by decide⟩)))) =
        (fun i => pure (ends j i)) from e, sequence_pure (ends j), pure_bind]
    rw [endpointNode, ← leafHash_eq]
    exact installed_structural p u ends high (.leaf j) _ (by decide : (1 : BitVec 8) ≠ 0)
  | succ h ih =>
    rw [Concrete.treeNode_succ_eq, endpointNode, simulateQ_bind, ih]
    apply bind_congr
    intro left
    rw [simulateQ_bind, ih]
    apply bind_congr
    intro right
    split
    · rename_i hh
      rw [← nodeHash_eq]
      exact installed_structural p u ends high (.node (h+1) j.val) _ (by decide : (2 : BitVec 8) ≠ 0)
    · exact simulateQ_pure ..

end XmssSecurity.Bridge
end
