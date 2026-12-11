module

public import XmssSecurity.Proof.PackedForgeryWitness
public import XmssSecurity.Correctness
import all XmssSecurity.Proof.PackedForgeryWitness
import all XmssSecurity.Proof.PackedKeyReplay
import all XmssSecurity.Proof.ConsistentQueryBound
import all XmssSecurity.Proof.PackedOpenings
import all XmssSecurity.Proof.VerifierWitness
import all Common.WithHash
import VCVio.OracleComp.QueryTracking.RandomOracle.CachePartial

/-!
# The root authenticated by the packed verifier

Folding the honest chain endpoints and the signer's sibling subtrees returns the
setup root. Only the backing oracle is used at Merkle and leaf addresses; its
values there can therefore also be evaluated through the installed chain oracle.
-/

public section
namespace XmssSecurity.Bridge
open OracleComp OracleSpec LeanXmss.VerifierWitness LeanXmss.ProgrammedChains
open LeanXmss.Verification
set_option backward.isDefEq.respectTransparency false

private abbrev leafFn (h : Hash) (p : PublicParameter) (ends : Ends) (j : Nat) : Id Digest :=
  let k := Concrete.merkleNodeOfNat j
  output h (leafInput p k (ends k))

private abbrev nodeFn (h : Hash) (p : PublicParameter) (l j : Nat) (xs : HashInput) : Id Digest :=
  output h (HashSig.hasherInput p (LeanXmss.hashDomainAddress (.node (l+1) j)) xs)

private theorem tree_at (back : Hash) (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (n j : Nat) (hn : n ≤ 32) (hj : j < 2^(32-n)) :
    let h := back.compose (installed p u ends high)
    simulateQ back (endpointNode p ends n (Concrete.merkleNodeOfNat j)) =
      HashSig.OverPermutation.buildTree (leafFn h p ends) (nodeFn h p) n j := by
  intro h
  induction n generalizing j with
  | zero =>
    unfold endpointNode HashSig.OverPermutation.buildTree leafFn
    let k := Concrete.merkleNodeOfNat j
    let xs := HashSig.digestsPayload (ends k)
    rw [← leafHash_eq]
    calc
      _ = simulateQ (back.compose (installed p u ends high)) (tweakableHashWithHash p (.leaf k) xs) := by
        rw [QueryImpl.simulateQ_compose,installed_structural p u ends high (.leaf k) xs (by decide : (1 : BitVec 8) ≠ 0)]
        rfl
      _ = _ := eval_hash h p (.leaf k) xs
  | succ n ih =>
    have child : 2*j+1 < 2^(32-n) := by
      rw [show 32-n = 32-(n+1)+1 by omega,pow_succ]; omega
    have small : j < 4294967296 := hj.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le 32 _))
    have left : Concrete.childNode (Concrete.merkleNodeOfNat j) false = Concrete.merkleNodeOfNat (2*j) := by
      apply Fin.ext; simp [Concrete.childNode,Concrete.merkleNodeOfNat,lifetime,treeHeight,Nat.mod_eq_of_lt small]
    have right : Concrete.childNode (Concrete.merkleNodeOfNat j) true = Concrete.merkleNodeOfNat (2*j+1) := by
      apply Fin.ext; simp [Concrete.childNode,Concrete.merkleNodeOfNat,lifetime,treeHeight,Nat.mod_eq_of_lt small]
    have val : (Concrete.merkleNodeOfNat j).val = j := Nat.mod_eq_of_lt small
    have lt : n < treeHeight := by change n < 32; omega
    rw [endpointNode,HashSig.OverPermutation.buildTree,simulateQ_bind]
    simp only [left,right,ih (2*j) (by omega) (by omega),ih (2*j+1) (by omega) child,
      simulateQ_bind,Common.bind_id,lt,dite_true]
    rw [← nodeHash_eq]
    change simulateQ back (tweakableHashWithHash p (.node (n+1) (Concrete.merkleNodeOfNat j).val) _) =
      output h (HashSig.hasherInput p (LeanXmss.hashDomainAddress (.node (n+1) j)) _)
    rw [val,← eval_hash]
    change _ = simulateQ (back.compose (installed p u ends high)) _
    rw [QueryImpl.simulateQ_compose,installed_structural p u ends high (.node (n+1) j) _ (by decide : (2 : BitVec 8) ≠ 0)]

/-- The witness verifier's reference root at any leaf equals the full setup tree,
for every completion of the shared backing oracle. -/
theorem packed_reference_root (back : Hash) (p : PublicParameter) (u : Position → Digest)
    (ends : Ends) (high : Position → BitVec 112) (k : LeafIndex) :
    let h := back.compose (installed p u ends high)
    let path := fun l : MerkleLevel => simulateQ back (endpointNode p ends l.val (Concrete.authenticationPathNode k l))
    referenceRoot h p k (fun i => u (k,i,⟨0,by decide⟩)) path =
      simulateQ back (endpointNode p ends treeHeight Concrete.rootNode) := by
  intro h path
  have start (i : LeanXmss.ChainIndex) : walk h p k i 0 3 (u (k,i,⟨0,by decide⟩)) = ends k i :=
    walk_table back p u ends high k i (⟨3,by decide⟩ : Digit)
  have key : Concrete.merkleNodeOfNat k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have ht := LeanXmss.Correctness.path_root (h := 32) (k := k.val) (leafFn h p ends) (nodeFn h p)
    (sibling path) (fun l hl => by
      simp only [sibling,show l < LeanXmss.logLifetime from hl,dite_true,path]
      exact tree_at back p u ends high l _ hl.le (sibling_lt k ⟨l,hl⟩))
  rw [show k.val / 2^32 = 0 from Nat.div_eq_of_lt k.isLt] at ht
  rw [referenceRoot,funext start,fold_eq]
  have leaf : leafFn h p ends k.val = output h (leafInput p k (ends k)) := by
    simp only [leafFn,key]
  rw [← leaf]
  exact ht.trans (tree_at back p u ends high 32 0 le_rfl (by decide)).symm

private theorem partial_child (p : PublicParameter) (ends : Ends) (c : QueryCache HashSpec)
    (n : Nat) (j : MerkleNode) (child : Bool)
    (live : ∃ v, simulateQ c.toPartialImpl (endpointNode p ends (n+1) j) = some v) :
    ∃ v, simulateQ c.toPartialImpl (endpointNode p ends n (Concrete.childNode j child)) = some v := by
  obtain ⟨v,ok⟩ := live
  rw [endpointNode,simulateQ_bind] at ok
  obtain ⟨l,hl,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [simulateQ_bind] at ok
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp ok
  cases child
  · exact ⟨l,hl⟩
  · exact ⟨r,hr⟩

attribute [local irreducible] endpointNode

private theorem partial_subtree (p : PublicParameter) (ends : Ends) (c : QueryCache HashSpec)
    (root : Digest) (ok : simulateQ c.toPartialImpl (endpointNode p ends treeHeight Concrete.rootNode) = some root)
    (m : Nat) (hm : m ≤ 32) (j : Nat) (hj : j < 2^m) :
    ∃ v, simulateQ c.toPartialImpl (endpointNode p ends (32-m) (Concrete.merkleNodeOfNat j)) = some v := by
  induction m generalizing j with
  | zero =>
    have hj0 : j = 0 := by simpa only [pow_zero,Nat.lt_one_iff] using hj
    subst j
    exact ⟨root,ok⟩
  | succ m ih =>
    have parent := ih (by omega) (j/2) (Nat.div_lt_of_lt_mul (by rw [pow_succ] at hj; omega))
    rw [show 32-m = 32-(m+1)+1 by omega] at parent
    rw [merkleNodeOfNat_child j]
    exact partial_child p ends c _ _ _ parent

/-- At a supported public key, every completion of the setup cache gives the same
authentication siblings. In particular the witness root is still the generated root
after the adversary, signer and verifier have extended that cache. -/
theorem supported_reference_root (p : PublicParameter) (u : Position → Digest) (ends : Ends)
    (high : Position → BitVec 112) (root : Digest) (c : QueryCache HashSpec) (back : Hash)
    (ok : (root,c) ∈ support ((simulateQ randomOracle (endpointNode p ends treeHeight Concrete.rootNode)).run ∅))
    (agrees : c.AgreesWithFn back) (k : LeafIndex) :
    referenceRoot (back.compose (installed p u ends high)) p k (fun i => u (k,i,⟨0,by decide⟩))
      (fun l => evalWithAnswerFn (Concrete.replayHash c) (endpointNode p ends l.val (Concrete.authenticationPathNode k l))) = root := by
  have partialRoot : simulateQ c.toPartialImpl (endpointNode p ends treeHeight Concrete.rootNode) = some root :=
    QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching _ (endpointNode p ends treeHeight Concrete.rootNode) ok
  have recorded : c.AgreesWithFn (Concrete.replayHash c) := by
    intro x w hw
    simp [Concrete.replayHash,hw]
  have path (l : MerkleLevel) : evalWithAnswerFn (Concrete.replayHash c)
      (endpointNode p ends l.val (Concrete.authenticationPathNode k l)) =
      simulateQ back (endpointNode p ends l.val (Concrete.authenticationPathNode k l)) := by
    have lt : l.val < 32 := l.isLt
    obtain ⟨v,seen⟩ := partial_subtree p ends c root partialRoot (32-l.val) (by omega) _ (sibling_lt k l)
    rw [show 32-(32-l.val) = l.val by omega] at seen
    exact (QueryCache.evalWithAnswerFn_eq_of_agreesWithFn recorded _ seen).trans
      (QueryCache.evalWithAnswerFn_eq_of_agreesWithFn agrees _ seen).symm
  refine (congrArg (referenceRoot (back.compose (installed p u ends high)) p k (fun i => u (k,i,⟨0,by decide⟩)))
    (funext path)).trans ?_
  exact (packed_reference_root back p u ends high k).trans (QueryCache.evalWithAnswerFn_eq_of_agreesWithFn agrees _ partialRoot)

end XmssSecurity.Bridge
end
