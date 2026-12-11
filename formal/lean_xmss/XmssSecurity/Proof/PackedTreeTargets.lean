module

public import XmssSecurity.Proof.PackedSetupCache
public import XmssSecurity.Proof.PackedReferenceRoot
import all XmssSecurity.Proof.PackedReferenceRoot
import all XmssSecurity.Proof.PackedKeyReplay
import all XmssSecurity.Proof.PackedSetupCache
import all XmssSecurity.Proof.PackedOpenings
import all XmssSecurity.Proof.VerifierWitness
import all XmssSecurity.Proof.ConsistentQueryBound
import Mathlib.Data.Nat.Bitwise
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-! # Fixed targets at the parent addresses appearing in an authentication path -/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec LeanXmss.VerifierWitness LeanXmss.ProgrammedChains LeanXmss.Verification
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] endpointNode

def packedParent (k : LeafIndex) (l : MerkleLevel) : MerkleNode :=
  ⟨k.val / 2^(l.val+1), lt_of_le_of_lt (Nat.div_le_self ..) k.isLt⟩

private theorem reachable (k : LeafIndex) (n : Nat) (hn : n ≤ 32) :
    k.val / 2^n < 2^(32-n) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [← pow_add,Nat.sub_add_cancel hn]
  exact k.isLt

/-- The digest of each reachable subtree is already fixed by a supported setup cache. -/
theorem fixed_subtree (p : PublicParameter) (ends : Ends) (root : Digest) (c : QueryCache HashSpec)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (back : Hash) (agrees : c.AgreesWithFn back) (n j : Nat) (hn : n ≤ 32) (hj : j < 2^(32-n)) :
    simulateQ back (endpointNode p ends n (Concrete.merkleNodeOfNat j)) =
      simulateQ (Concrete.replayHash c) (endpointNode p ends n (Concrete.merkleNodeOfNat j)) := by
  have rootSeen : simulateQ c.toPartialImpl (endpointNode p ends treeHeight Concrete.rootNode) = some root :=
    QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching _ (endpointNode p ends treeHeight Concrete.rootNode) setup
  obtain ⟨v,seen⟩ := partial_subtree p ends c root rootSeen (32-n) (by omega) _ hj
  rw [show 32-(32-n) = n by omega] at seen
  have recorded : c.AgreesWithFn (Concrete.replayHash c) := by
    intro x w hw
    simp [Concrete.replayHash,hw]
  exact (QueryCache.evalWithAnswerFn_eq_of_agreesWithFn agrees _ seen).trans
    (QueryCache.evalWithAnswerFn_eq_of_agreesWithFn recorded _ seen).symm

attribute [local irreducible] simulateQ LeanXmss.VerifierWitness.output

private theorem child_eq (j : MerkleNode) (b : Bool) :
    Concrete.childNode j b = Concrete.merkleNodeOfNat (2*j.val + if b then 1 else 0) := by
  cases b <;> rfl

private theorem ordered_pair (f : Nat → Digest) (k l : Nat) :
    (if k.testBit l then HashSig.OverPermutation.nodePayload (f ((k/2^l) ^^^ 1)) (f (k/2^l))
    else HashSig.OverPermutation.nodePayload (f (k/2^l)) (f ((k/2^l) ^^^ 1))) =
    HashSig.OverPermutation.nodePayload (f (2*(k/2^(l+1))+0)) (f (2*(k/2^(l+1))+1)) := by

  rw [Nat.testBit_eq_decide_div_mod_eq,pow_succ,← Nat.div_div_eq_div_mul]
  generalize k / 2^l = z
  by_cases odd : z % 2 = 1
  · simp only [odd,decide_true,ite_true,Nat.xor_one_of_odd (Nat.odd_iff.mpr odd),Nat.add_zero]
    rw [show 2*(z/2) = z-1 by omega,show z-1+1 = z by omega]
  · simp only [odd,decide_false,Bool.false_eq_true,ite_false,Nat.xor_one_of_even (n := z) (Nat.even_iff.mpr (by omega)),Nat.add_zero]
    rw [show 2*(z/2) = z by omega]

/-- The input used by an honest authentication path at level `l` is the canonical
pair of child digests for its parent. Both are fixed before the adversary starts. -/
theorem packed_path_target (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (root : Digest) (c : QueryCache HashSpec) (back : Hash)
    (setup : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (agrees : c.AgreesWithFn back) (k : LeafIndex) (l : MerkleLevel) :
    let h := back.compose (installed p u ends high)
    let path := fun s : MerkleLevel => evalWithAnswerFn (Concrete.replayHash c)
      (endpointNode p ends s.val (Concrete.authenticationPathNode k s))
    pathInput p k l.val (fold h p k (sibling path) l.val (output h (leafInput p k (ends k))))
      (sibling path l.val) = canonicalInput (Concrete.replayHash c) p u ends (.node l (packedParent k l)) := by
  intro h path
  let node (i j : Nat) := simulateQ (Concrete.replayHash c) (endpointNode p ends i (Concrete.merkleNodeOfNat j))
  have tree (i j : Nat) (hi : i ≤ 32) (hj : j < 2^(32-i)) :
      node i j = HashSig.OverPermutation.buildTree (leafFn h p ends) (nodeFn h p) i j :=
    (fixed_subtree p ends root c setup back agrees i j hi hj).symm.trans (tree_at back p u ends high i j hi hj)
  have leaf : leafFn h p ends k.val = output h (leafInput p k (ends k)) := by
    have key : Concrete.merkleNodeOfNat k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [leafFn,key]
  have ancestor := LeanXmss.Correctness.path_root (h := l.val) (k := k.val) (leafFn h p ends) (nodeFn h p)
    (sibling path) (fun i hi => by
      simp only [sibling,show i < LeanXmss.logLifetime from lt_trans hi l.isLt,dite_true,path]
      exact tree i _ (by have := l.isLt; change l.val < 32 at this; omega) (sibling_lt k ⟨i,lt_trans hi l.isLt⟩))
  have partialTree : fold h p k (sibling path) l.val (output h (leafInput p k (ends k))) =
      node l.val (k.val/2^l.val) := by
    rw [fold_eq,← leaf,tree _ _ l.isLt.le (reachable k _ l.isLt.le)]
    exact ancestor
  rw [partialTree]
  simp only [pathInput,sibling,show l.val < LeanXmss.logLifetime from l.isLt,dite_true,path,canonicalInput,packedParent,child_eq]
  rw [← node_input, ← LeanXmss.hasherInput_hashDomainAddress]
  exact congrArg (HashSig.hasherInput p (LeanXmss.hashDomainAddress (.node (l.val+1) (k.val/2^(l.val+1)))))
    (ordered_pair (node l.val) k.val l.val)

end XmssSecurity.Bridge
end
