module

public import XmssSecurity.Proof.PackedReferenceRoot
public import XmssSecurity.Proof.PackedSetupCache
import all XmssSecurity.Proof.PackedReferenceRoot
import all XmssSecurity.Proof.PackedSetupCache
import all XmssSecurity.Proof.PackedOpenings
import all XmssSecurity.Proof.ConsistentQueryBound
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-! # Setup records the full Keccak reply for every reachable leaf and parent input -/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec LeanXmss.VerifierWitness LeanXmss.ProgrammedChains
set_option backward.isDefEq.respectTransparency false

private theorem partial_tweak (c : QueryCache HashSpec) (p : PublicParameter) (s : HashDomain)
    (xs : HashInput) (v : Digest) (ok : simulateQ c.toPartialImpl (Concrete.tweakableHash p s xs) = some v) :
    ∃ w, c (tweakableHashInput p s xs) = some w := by
  rw [Concrete.tweakableHash,simulateQ_bind] at ok
  obtain ⟨w,hw,_⟩ := Option.bind_eq_some_iff.mp ok
  rw [Concrete.oracleHash,simulateQ_HasQuery_query] at hw
  exact ⟨w,hw⟩

attribute [local irreducible] endpointNode

private theorem seen_at (p : PublicParameter) (ends : Ends) (root : Digest) (c : QueryCache HashSpec)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (n : Nat) (j : MerkleNode) (hn : n ≤ 32) (hj : j.val < 2^(32-n)) :
    ∃ v, simulateQ c.toPartialImpl (endpointNode p ends n j) = some v := by
  have rootSeen : simulateQ c.toPartialImpl (endpointNode p ends treeHeight Concrete.rootNode) = some root :=
    QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching _ (endpointNode p ends treeHeight Concrete.rootNode) setup
  have seen := partial_subtree p ends c root rootSeen (32-n) (by omega) _ hj
  rwa [show 32-(32-n) = n by omega, show Concrete.merkleNodeOfNat j.val = j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at seen

/-- The complete leaf hash reply is already in the shared cache after setup. -/
theorem packed_recorded_leaf (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (root : Digest) (c : QueryCache HashSpec)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (k : LeafIndex) : ∃ w, c (canonicalInput (Concrete.replayHash c) p u ends (.leaf k)) = some w := by
  obtain ⟨v,ok⟩ := seen_at p ends root c setup 0 k (by decide) k.isLt
  rw [endpointNode,Concrete.leafHash] at ok
  rw [canonicalInput, leafInput, LeanXmss.hasherInput_hashDomainAddress, leaf_input]
  exact partial_tweak c p (.leaf k) (Concrete.leafPayload (ends k)) v ok

/-- The cache contains the canonical input at each parent that occurs in the full tree. -/
theorem packed_recorded_parent (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (root : Digest) (c : QueryCache HashSpec)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (l : MerkleLevel) (j : MerkleNode) (hj : j.val < 2^(32-(l.val+1))) :
    ∃ w, c (canonicalInput (Concrete.replayHash c) p u ends (.node l j)) = some w := by
  have lt : l.val < 32 := l.isLt
  obtain ⟨v,ok⟩ := seen_at p ends root c setup _ j (by omega) hj
  rw [endpointNode,simulateQ_bind] at ok
  obtain ⟨left,hl,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [simulateQ_bind] at ok
  obtain ⟨right,hr,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [dite_eq_left l.isLt,Concrete.nodeHash] at ok
  have recorded : c.AgreesWithFn (Concrete.replayHash c) := by
    intro x w hw
    simp [Concrete.replayHash,hw]
  have L := QueryCache.evalWithAnswerFn_eq_of_agreesWithFn recorded _ hl
  have R := QueryCache.evalWithAnswerFn_eq_of_agreesWithFn recorded _ hr
  unfold canonicalInput
  change ∃ w, c (tweakableHashInput p _ (Concrete.nodePayload (evalWithAnswerFn _ _) (evalWithAnswerFn _ _))) = some w
  rw [L,R]
  exact partial_tweak _ _ _ _ _ ok

end XmssSecurity.Bridge
end
