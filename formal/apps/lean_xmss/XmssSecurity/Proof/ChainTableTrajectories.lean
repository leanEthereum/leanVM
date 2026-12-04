module

public import XmssSecurity.Proof.BoundedFirstLaneCoupling
public import XmssSecurity.Proof.ConsistentQueryBound
public import XmssSecurity.Proof.ForgeryCases
public import Init.Data.Vector.OfFn

-- XmssSecurity/Proof/TreeQueryBound.lean
section

@[expose] public section

open OracleComp OracleSpec

namespace XmssSecurity

def TreeCovers (levels : Nat) (node : MerkleNode) (leafIndex : LeafIndex) : Prop :=
  node.val * 2 ^ levels ≤ leafIndex.val ∧ leafIndex.val < (node.val + 1) * 2 ^ levels

def TreeSubtreeValid (levels : Nat) (node : MerkleNode) : Prop :=
  (node.val + 1) * 2 ^ levels ≤ lifetime

instance (levels : Nat) (node : MerkleNode) (leafIndex : LeafIndex) :
    Decidable (TreeCovers levels node leafIndex) := by
  unfold TreeCovers
  infer_instance

theorem childNode_val_of_subtreeValid_succ (levels : Nat) (node : MerkleNode)
    (right : Bool) (hvalid : TreeSubtreeValid (levels + 1) node) :
    (Concrete.childNode node right).val = 2 * node.val + if right then 1 else 0 := by
  rw [Concrete.childNode, Concrete.merkleNodeOfNat]
  apply Nat.mod_eq_of_lt
  unfold TreeSubtreeValid at hvalid
  rw [pow_succ] at hvalid
  have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
  split <;> nlinarith

theorem childNode_subtreeValid (levels : Nat) (node : MerkleNode)
    (right : Bool) (hvalid : TreeSubtreeValid (levels + 1) node) :
    TreeSubtreeValid levels (Concrete.childNode node right) := by
  unfold TreeSubtreeValid
  rw [childNode_val_of_subtreeValid_succ levels node right hvalid]
  unfold TreeSubtreeValid at hvalid
  rw [pow_succ] at hvalid
  have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
  split <;> nlinarith

theorem treeCovers_children_sum (levels : Nat) (node : MerkleNode) (leafIndex : LeafIndex)
    (hvalid : TreeSubtreeValid (levels + 1) node) :
    (if TreeCovers levels (Concrete.childNode node false) leafIndex then 1 else 0) +
        (if TreeCovers levels (Concrete.childNode node true) leafIndex then 1 else 0) =
      if TreeCovers (levels + 1) node leafIndex then 1 else 0 := by
  by_cases hleft : TreeCovers levels (Concrete.childNode node false) leafIndex
  <;> by_cases hright : TreeCovers levels (Concrete.childNode node true) leafIndex
  <;> by_cases hparent : TreeCovers (levels + 1) node leafIndex
  <;> simp only [hleft, hright, hparent, ↓reduceIte]
  all_goals
    unfold TreeCovers at hleft hright hparent
    simp only [childNode_val_of_subtreeValid_succ levels node false hvalid,
      childNode_val_of_subtreeValid_succ levels node true hvalid,
      Bool.false_eq_true, ↓reduceIte] at hleft hright
    rw [pow_succ] at hparent
    have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
    ring_nf at hleft hright hparent
    omega

theorem Concrete.treeNode_queryBound_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLeafIndex : LeafIndex) (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node) :
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.leaf targetLeafIndex))
        (if TreeCovers levels node targetLeafIndex then 1 else 0) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      by_cases hcover : TreeCovers 0 node targetLeafIndex
      · have heq : node = targetLeafIndex := by
          apply Fin.ext
          unfold TreeCovers at hcover
          simp only [pow_zero, mul_one] at hcover
          omega
        subst targetLeafIndex
        simpa [hcover] using
          Concrete.leafAt_queryBound_leafAddress parameter secret node node
      · have hne : node ≠ targetLeafIndex := by
          intro heq
          subst targetLeafIndex
          apply hcover
          unfold TreeCovers
          simp
        simpa [hcover] using
          Concrete.leafAt_queryBound_zero_at_other_leaf parameter secret node
            targetLeafIndex hne
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      have hleft := ih (Concrete.childNode node false)
        (Nat.le_of_succ_le hlevels) hleftValid
      have hright := ih (Concrete.childNode node true)
        (Nat.le_of_succ_le hlevels) hrightValid
      rw [Concrete.treeNode_succ_eq]
      have hcontinuation (left : Digest) :
          (do
            let right ← Concrete.treeNode parameter secret levels
              (Concrete.childNode node true)
            Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
            OracleComp HashSpec Digest).IsQueryBoundP
              (AtHashAddress parameter (.leaf targetLeafIndex))
              (if TreeCovers levels (Concrete.childNode node true) targetLeafIndex then 1 else 0) := by
        refine OracleComp.isQueryBoundP_bind (m := 0) hright ?_
        intro right _
        exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
          (.leaf targetLeafIndex) (.merkle ⟨levels, hlevel⟩ node)
          (Concrete.nodePayload left right) (by simp)
      have hall := OracleComp.isQueryBoundP_bind hleft
        (fun left _ => hcontinuation left)
      simpa only [hlevel, ↓reduceDIte, Nat.add_zero,
        treeCovers_children_sum levels node targetLeafIndex hvalid] using hall

/-! ### Key generation's honest computation by part

The bottom trees query only bottom chain, leaf and Merkle domains, the top grinding and the top tree
only top domains, so a predicate that rejects the top domains is bounded by the bottom trees alone. -/

/-- A predicate rejecting every input of the top layer's domains. -/
def RejectsTop (parameter : PublicParameter) (p : HashInput → Prop) : Prop :=
  ∀ domain payload, domain.isTop = true → ¬ p (tweakableHashInput parameter domain payload)

/-- A predicate rejecting every input of the bottom chain, leaf and Merkle domains. -/
def RejectsBottomTree (parameter : PublicParameter) (p : HashInput → Prop) : Prop :=
  ∀ domain payload, domain.isTop = false → (∀ leafIndex, domain ≠ .encoding leafIndex) →
    ¬ p (tweakableHashInput parameter domain payload)

-- The top tree is fully concrete at `treeHeight`; keep elaboration from unfolding it.
attribute [local irreducible] Concrete.topTreeNode

theorem Concrete.tweakableHash_queryBound_zero_of_not
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (p : HashInput → Prop) [DecidablePred p]
    (hnot : ¬ p (tweakableHashInput parameter domain payload)) :
    (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  simp [Concrete.tweakableHash, Concrete.oracleHash, hnot]

section HonestKeygenParts

variable (parameter : PublicParameter) (p : HashInput → Prop) [DecidablePred p]

theorem Concrete.topChainWalk_queryBound_zero_of_rejectsTop (htop : RejectsTop parameter p)
    (key : TopIndex) (chain : ChainIndex) (position steps : Nat) (value : Digest) :
    (Concrete.topChainWalk parameter key chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  induction steps with
  | zero => simp [Concrete.topChainWalk]
  | succ steps ih =>
      rw [Concrete.topChainWalk]
      refine OracleComp.isQueryBoundP_bind (m := 0) ih ?_
      intro previous _
      split
      · exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p (htop _ _ rfl)
      · simp

theorem Concrete.topTreeNode_queryBound_zero_of_rejectsTop (htop : RejectsTop parameter p)
    (topSecret : TopIndex → ChainIndex → Digest) (levels : Nat) (node : TopNode) :
    (Concrete.topTreeNode parameter topSecret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.topTreeNode, Concrete.topLeafAt]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (Concrete.sequenceFin_queryBound_zero _ p fun chain =>
          Concrete.topChainWalk_queryBound_zero_of_rejectsTop parameter p htop _ _ _ _ _) ?_
      intro endpoints _
      exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p (htop _ _ rfl)
  | succ levels ih =>
      rw [Concrete.topTreeNode]
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) ?_
      intro left _
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) ?_
      intro right _
      split
      · exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p (htop _ _ rfl)
      · simp

theorem Concrete.topSignFrom_queryBound_zero_of_rejectsTop (htop : RejectsTop parameter p)
    (key : TopIndex) (root : Digest) (base : Randomness) (attempts trial : Nat) :
    (Concrete.topSignFrom parameter key root base attempts trial :
      OracleComp HashSpec (Option (Randomness × Encoding))).IsQueryBoundP p 0 := by
  induction attempts generalizing trial with
  | zero => simp [Concrete.topSignFrom]
  | succ attempts ih =>
      rw [Concrete.topSignFrom]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p (htop _ _ rfl)) ?_
      intro digest _
      split
      · simp
      · exact ih _

theorem Concrete.chainWalk_queryBound_zero_of_rejectsBottomTree
    (hbottom : RejectsBottomTree parameter p)
    (leafIndex : LeafIndex) (chain : ChainIndex) (position steps : Nat) (value : Digest) :
    (Concrete.chainWalk parameter leafIndex chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  induction steps with
  | zero => simp [Concrete.chainWalk]
  | succ steps ih =>
      rw [Concrete.chainWalk]
      refine OracleComp.isQueryBoundP_bind (m := 0) ih ?_
      intro previous _
      split
      · exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p
          (hbottom _ _ rfl (by simp))
      · simp

theorem Concrete.treeNode_queryBound_zero_of_rejectsBottomTree
    (hbottom : RejectsBottomTree parameter p)
    (secret : LeafIndex → ChainIndex → Digest) (levels : Nat) (node : MerkleNode) :
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP p 0 := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq, Concrete.leafAt]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (Concrete.sequenceFin_queryBound_zero _ p fun chain =>
          Concrete.chainWalk_queryBound_zero_of_rejectsBottomTree parameter p hbottom _ _ _ _ _) ?_
      intro endpoints _
      exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p
        (hbottom _ _ rfl (by simp))
  | succ levels ih =>
      rw [Concrete.treeNode_succ_eq]
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) ?_
      intro left _
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) ?_
      intro right _
      split
      · exact Concrete.tweakableHash_queryBound_zero_of_not parameter _ _ p
          (hbottom _ _ rfl (by simp))
      · simp

variable (secret : LeafIndex → ChainIndex → Digest) (topSecret : TopIndex → ChainIndex → Digest)
  (topBase : TopIndex → Digest → OracleComp HashSpec Randomness)

/-- Key generation's honest computation is bounded by its bottom trees, for a predicate rejecting
the top domains and met by no top base query. -/
theorem Concrete.honestKeygen_queryBound_of_bottomTrees (bound : TopIndex → Nat) (n : Nat)
    (htop : RejectsTop parameter p) (hbase : ∀ key root, (topBase key root).IsQueryBoundP p 0)
    (htrees : ∀ key, (Concrete.treeNode parameter secret treeHeight (Concrete.bottomRootNode key) :
      OracleComp HashSpec Digest).IsQueryBoundP p (bound key))
    (hsequence : ∀ computation : TopIndex → OracleComp HashSpec (Option (Randomness × Encoding)),
      (∀ key, (computation key).IsQueryBoundP p (bound key)) →
        (Concrete.sequenceFin computation).IsQueryBoundP p n) :
    (Concrete.honestKeygen parameter secret topSecret topBase :
      OracleComp HashSpec _).IsQueryBoundP p n := by
  unfold Concrete.honestKeygen
  refine OracleComp.IsQueryBoundP.mono (n := n + (0 + 0))
    (OracleComp.isQueryBoundP_bind (hsequence _ fun key => ?_) fun _ _ =>
      OracleComp.isQueryBoundP_bind
        (Concrete.topTreeNode_queryBound_zero_of_rejectsTop parameter p htop topSecret _ _)
        fun _ _ => OracleComp.isQueryBoundP_pure p _ _) (by omega)
  exact OracleComp.IsQueryBoundP.mono (n := bound key + (0 + 0))
    (OracleComp.isQueryBoundP_bind (htrees key) fun root _ =>
      OracleComp.isQueryBoundP_bind (hbase key root) fun base _ =>
        Concrete.topSignFrom_queryBound_zero_of_rejectsTop parameter p htop key root base _ 0)
    (by omega)

/-- Key generation's honest computation makes no query rejected by both layers' trees and grinding. -/
theorem Concrete.honestKeygen_queryBound_zero
    (htop : RejectsTop parameter p) (hbottom : RejectsBottomTree parameter p)
    (hbase : ∀ key root, (topBase key root).IsQueryBoundP p 0) :
    (Concrete.honestKeygen parameter secret topSecret topBase :
      OracleComp HashSpec _).IsQueryBoundP p 0 :=
  Concrete.honestKeygen_queryBound_of_bottomTrees parameter p secret topSecret topBase (fun _ => 0) 0
    htop hbase
    (fun _ => Concrete.treeNode_queryBound_zero_of_rejectsBottomTree parameter p hbottom secret _ _)
    fun computation h => Concrete.sequenceFin_queryBound_zero computation p h

/-- Key generation's honest computation queries an address of one bottom tree at most once. -/
theorem Concrete.honestKeygen_queryBound_one (target : TopIndex)
    (htop : RejectsTop parameter p) (hbase : ∀ key root, (topBase key root).IsQueryBoundP p 0)
    (htarget : (Concrete.treeNode parameter secret treeHeight (Concrete.bottomRootNode target) :
      OracleComp HashSpec Digest).IsQueryBoundP p 1)
    (hother : ∀ key, key ≠ target →
      (Concrete.treeNode parameter secret treeHeight (Concrete.bottomRootNode key) :
        OracleComp HashSpec Digest).IsQueryBoundP p 0) :
    (Concrete.honestKeygen parameter secret topSecret topBase :
      OracleComp HashSpec _).IsQueryBoundP p 1 :=
  Concrete.honestKeygen_queryBound_of_bottomTrees parameter p secret topSecret topBase
    (fun key => if key = target then 1 else 0) 1 htop hbase
    (fun key => by split <;> rename_i h <;> [exact h ▸ htarget; exact hother key h])
    fun computation h => Concrete.sequenceFin_queryBound_one computation p target
      (by simpa using h target) fun key hne => by simpa [hne] using h key

end HonestKeygenParts

theorem rejectsTop_atHashAddress (parameter : PublicParameter) (target : HashDomain)
    (htarget : target.isTop = false) : RejectsTop parameter (AtHashAddress parameter target) := by
  intro domain payload hdomain hat
  rw [atHashAddress_tweakableHashInput_iff] at hat
  subst hat
  simp [htarget] at hdomain

theorem treeCovers_bottomRootNode_iff (key : TopIndex) (leafIndex : LeafIndex) :
    TreeCovers treeHeight (Concrete.bottomRootNode key) leafIndex ↔ key = topKeyOf leafIndex := by
  have hleaf := leafIndex.isLt
  simp only [TreeCovers, Concrete.bottomRootNode, topKeyOf, Fin.ext_iff, treeHeight, lifetime] at hleaf ⊢
  omega

theorem treeSubtreeValid_bottomRootNode (key : TopIndex) :
    TreeSubtreeValid treeHeight (Concrete.bottomRootNode key) := by
  have hkey := key.isLt
  simp only [TreeSubtreeValid, Concrete.bottomRootNode, topLifetime, treeHeight, lifetime] at hkey ⊢
  omega

/-- The honest computation of key generation queries each bottom leaf address at most once. -/
theorem Concrete.rootTree_queryBound_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (targetLeafIndex : LeafIndex) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP
        (AtHashAddress parameter (.leaf targetLeafIndex)) 1 := by
  refine Concrete.honestKeygen_queryBound_one parameter _ secret topSecret _ (topKeyOf targetLeafIndex)
    (rejectsTop_atHashAddress parameter _ rfl) (fun _ _ => by simp) ?_ ?_
  · simpa [(treeCovers_bottomRootNode_iff _ _).2 rfl] using
      Concrete.treeNode_queryBound_leafAddress parameter secret targetLeafIndex treeHeight
        (Concrete.bottomRootNode (topKeyOf targetLeafIndex)) le_rfl (treeSubtreeValid_bottomRootNode _)
  · intro key hne
    simpa [treeCovers_bottomRootNode_iff, hne] using
      Concrete.treeNode_queryBound_leafAddress parameter secret targetLeafIndex treeHeight
        (Concrete.bottomRootNode key) le_rfl (treeSubtreeValid_bottomRootNode _)

/-- A supported execution of key generation's honest computation from an empty cache contains at most one input at each bottom leaf address. -/
theorem Concrete.CacheReplay.rootTree_cache_unique_leafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (result : Digest × (TopIndex → Option (Randomness × Encoding))) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅))
    (targetLeafIndex : LeafIndex) (left right : HashInput)
    (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress parameter (.leaf targetLeafIndex) left)
    (hrightP : AtHashAddress parameter (.leaf targetLeafIndex) right)
    (hleft : cache left = some leftOutput)
    (hright : cache right = some rightOutput) :
    left = right :=
  Concrete.CacheReplay.cache_unique_of_query_bound_one
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _)
    (AtHashAddress parameter (.leaf targetLeafIndex)) ∅ cache result
    (Concrete.rootTree_queryBound_leafAddress parameter secret topSecret topBase targetLeafIndex)
    (by simp) hmem left right leftOutput rightOutput hleftP hrightP hleft hright

theorem Concrete.treeNode_queryBound_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node) :
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep))
        (if TreeCovers levels node targetLeafIndex then 1 else 0) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      by_cases hcover : TreeCovers 0 node targetLeafIndex
      · have heq : node = targetLeafIndex := by
          apply Fin.ext
          unfold TreeCovers at hcover
          simp only [pow_zero, mul_one] at hcover
          omega
        subst targetLeafIndex
        simpa [hcover] using
          Concrete.leafAt_queryBound_chainAddress parameter secret node node
            targetChain targetStep
      · have hne : node ≠ targetLeafIndex := by
          intro heq
          subst targetLeafIndex
          apply hcover
          unfold TreeCovers
          simp
        simpa [hcover] using
          Concrete.leafAt_queryBound_zero_chainAddress_at_other_leafIndex parameter secret node
            targetLeafIndex targetChain targetStep hne
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      have hleft := ih (Concrete.childNode node false)
        (Nat.le_of_succ_le hlevels) hleftValid
      have hright := ih (Concrete.childNode node true)
        (Nat.le_of_succ_le hlevels) hrightValid
      rw [Concrete.treeNode_succ_eq]
      have hcontinuation (left : Digest) :
          (do
            let right ← Concrete.treeNode parameter secret levels
              (Concrete.childNode node true)
            Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
            OracleComp HashSpec Digest).IsQueryBoundP
              (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep))
              (if TreeCovers levels (Concrete.childNode node true) targetLeafIndex then 1 else 0) := by
        refine OracleComp.isQueryBoundP_bind (m := 0) hright ?_
        intro right _
        exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
          (.chain targetLeafIndex targetChain targetStep) (.merkle ⟨levels, hlevel⟩ node)
          (Concrete.nodePayload left right) (by simp)
      have hall := OracleComp.isQueryBoundP_bind hleft
        (fun left _ => hcontinuation left)
      simpa only [hlevel, ↓reduceDIte, Nat.add_zero,
        treeCovers_children_sum levels node targetLeafIndex hvalid] using hall

/-- The honest computation of key generation queries each bottom chain-step address at most once. -/
theorem Concrete.rootTree_queryBound_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP
        (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) 1 := by
  refine Concrete.honestKeygen_queryBound_one parameter _ secret topSecret _ (topKeyOf targetLeafIndex)
    (rejectsTop_atHashAddress parameter _ rfl) (fun _ _ => by simp) ?_ ?_
  · simpa [(treeCovers_bottomRootNode_iff _ _).2 rfl] using
      Concrete.treeNode_queryBound_chainAddress parameter secret targetLeafIndex targetChain
        targetStep treeHeight (Concrete.bottomRootNode (topKeyOf targetLeafIndex)) le_rfl
        (treeSubtreeValid_bottomRootNode _)
  · intro key hne
    simpa [treeCovers_bottomRootNode_iff, hne] using
      Concrete.treeNode_queryBound_chainAddress parameter secret targetLeafIndex targetChain
        targetStep treeHeight (Concrete.bottomRootNode key) le_rfl (treeSubtreeValid_bottomRootNode _)

/-- A supported execution of key generation's honest computation from an empty cache contains at most one input at each bottom chain-step address. -/
theorem Concrete.CacheReplay.rootTree_cache_unique_chainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (result : Digest × (TopIndex → Option (Randomness × Encoding))) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅))
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep) left)
    (hrightP : AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep) right)
    (hleft : cache left = some leftOutput)
    (hright : cache right = some rightOutput) :
    left = right :=
  Concrete.CacheReplay.cache_unique_of_query_bound_one
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _)
    (AtHashAddress parameter (.chain targetLeafIndex targetChain targetStep)) ∅ cache result
    (Concrete.rootTree_queryBound_chainAddress parameter secret topSecret topBase targetLeafIndex
      targetChain targetStep)
    (by simp) hmem left right leftOutput rightOutput hleftP hrightP hleft hright
end XmssSecurity
end

end

-- XmssSecurity/Proof/AuthenticationPathNodes.lean
section

@[expose] public section

/-!
# Authentication path nodes lie inside the tree

The ancestor of a leaf index `levels` levels up (`Concrete.CacheReplay.pathNode`) is a valid subtree
at that height, its leaves all below `lifetime` (`treeSubtreeValid_pathNode`), and so is every node
of the leaf's authentication path at its level (`authenticationPathNode_subtreeValid`).
-/

namespace XmssSecurity

theorem treeSubtreeValid_pathNode
    (leafIndex : LeafIndex) (levels : Nat) (hlevels : levels ≤ treeHeight) :
    TreeSubtreeValid levels
      (Concrete.CacheReplay.pathNode leafIndex levels) := by
  have hfactor :
      2 ^ (2 * treeHeight - levels) * 2 ^ levels = lifetime := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rfl
  have hquotient : leafIndex.val / 2 ^ levels < 2 ^ (2 * treeHeight - levels) := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
    rw [hfactor]
    exact leafIndex.isLt
  have hpath :
      (Concrete.CacheReplay.pathNode leafIndex levels).val =
        leafIndex.val / 2 ^ levels := by
    unfold Concrete.CacheReplay.pathNode Concrete.merkleNodeOfNat
    exact Nat.mod_eq_of_lt
      ((Nat.div_le_self leafIndex.val _).trans_lt leafIndex.isLt)
  unfold TreeSubtreeValid
  rw [hpath]
  nlinarith

theorem authenticationPathNode_subtreeValid
    (leafIndex : LeafIndex) (level : MerkleLevel) :
    TreeSubtreeValid level.val
      (Concrete.authenticationPathNode leafIndex level) := by
  have hparent : TreeSubtreeValid (level.val + 1)
      (Concrete.CacheReplay.pathNode leafIndex (level.val + 1)) :=
    treeSubtreeValid_pathNode leafIndex (level.val + 1) (by omega)
  have hchildren := Concrete.CacheReplay.pathNode_children
    leafIndex level.val level.isLt
  by_cases hbit : leafIndex.val.testBit level.val = true
  · rw [ite_eq_left hbit] at hchildren
    have hvalid := childNode_subtreeValid level.val
      (Concrete.CacheReplay.pathNode leafIndex (level.val + 1)) false hparent
    rw [hchildren.1] at hvalid
    exact hvalid
  · rw [ite_eq_right hbit] at hchildren
    have hvalid := childNode_subtreeValid level.val
      (Concrete.CacheReplay.pathNode leafIndex (level.val + 1)) true hparent
    rw [hchildren.2] at hvalid
    exact hvalid

end XmssSecurity
end

end

-- XmssSecurity/Proof/HonestKeygenRun.lean
section

@[expose] public section

/-!
# Runs inside key generation's honest computation

A lazy random-oracle run of `Concrete.honestKeygen` contains a run of every bottom tree and of the top
tree, each ending in a cache below the final one; a tree's run contains a run of each of its subtrees,
and a chain walk's run a run of each of its prefixes. Every replay of such a run is stable in the final
cache and all larger ones.
-/

open OracleComp OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

-- The top tree is fully concrete at `treeHeight`; keep elaboration from unfolding it.
attribute [local irreducible] Concrete.topTreeNode

/-- A run of a computation that ends below `cache`. -/
def RunsBelow {α : Type} (computation : OracleComp HashSpec α) (cache : QueryCache HashSpec) : Prop :=
  ∃ beforeCache afterCache value,
    (value, afterCache) ∈ support ((simulateQ randomOracle computation).run beforeCache) ∧
      afterCache ≤ cache

theorem RunsBelow.mono {α : Type} {computation : OracleComp HashSpec α}
    {cache largerCache : QueryCache HashSpec} (hrun : RunsBelow computation cache)
    (hle : cache ≤ largerCache) : RunsBelow computation largerCache := by
  obtain ⟨beforeCache, afterCache, value, hmem, hafter⟩ := hrun
  exact ⟨beforeCache, afterCache, value, hmem, hafter.trans hle⟩

/-- A computation that ran below `cache` replays the same from `cache` and from any larger cache. -/
theorem RunsBelow.eval_eq {α : Type} {computation : OracleComp HashSpec α}
    {cache : QueryCache HashSpec} (hrun : RunsBelow computation cache)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache) :
    evalWithAnswerFn (answerFn cache) computation =
      evalWithAnswerFn (answerFn largerCache) computation := by
  obtain ⟨beforeCache, afterCache, value, hmem, hafter⟩ := hrun
  rw [eval_answerFn_largerCache_eq_of_mem_support computation beforeCache afterCache cache value
      hmem hafter,
    eval_answerFn_largerCache_eq_of_mem_support computation beforeCache afterCache largerCache value
      hmem (hafter.trans hle)]

/-- A computation that ran below `cache` reruns from any larger cache as a replay of `cache`. -/
theorem RunsBelow.run_eq {α : Type} {computation : OracleComp HashSpec α}
    {cache : QueryCache HashSpec} (hrun : RunsBelow computation cache)
    (largerCache : QueryCache HashSpec) (hle : cache ≤ largerCache) :
    (simulateQ randomOracle computation).run largerCache =
      pure (evalWithAnswerFn (answerFn cache) computation, largerCache) := by
  obtain ⟨beforeCache, afterCache, value, hmem, hafter⟩ := hrun
  rw [eval_answerFn_largerCache_eq_of_mem_support computation beforeCache afterCache cache value
    hmem hafter]
  exact randomOracle_rerun_largerCache_eq_pure_of_mem_support computation beforeCache afterCache
    largerCache value hmem (hafter.trans hle)

theorem runsBelow_bind_left {α β : Type} {first : OracleComp HashSpec α}
    {next : α → OracleComp HashSpec β} {initialCache cache : QueryCache HashSpec} {result : β}
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle (first >>= next)).run initialCache)) :
    ∃ value middleCache,
      (value, middleCache) ∈ support ((simulateQ randomOracle first).run initialCache) ∧
      (result, cache) ∈ support ((simulateQ randomOracle (next value)).run middleCache) ∧
      middleCache ≤ cache := by
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨value, middleCache⟩, hfirst, hnext⟩ := hmem
  exact ⟨value, middleCache, hfirst, hnext, randomOracle_cache_le _ _ _ hnext⟩

theorem runsBelow_sequenceFin {α : Type} {n : Nat}
    (computation : Fin n → OracleComp HashSpec α) (target : Fin n)
    (initialCache cache : QueryCache HashSpec) (values : Fin n → α)
    (hmem : (values, cache) ∈ support
      ((simulateQ randomOracle (Concrete.sequenceFin computation)).run initialCache)) :
    RunsBelow (computation target) cache := by
  induction n generalizing initialCache with
  | zero => exact Fin.elim0 target
  | succ n ih =>
      rw [Concrete.sequenceFin] at hmem
      obtain ⟨head, headCache, hhead, hrest, hheadLe⟩ := runsBelow_bind_left hmem
      obtain rfl | ⟨tailTarget, rfl⟩ := target.eq_zero_or_eq_succ
      · exact ⟨initialCache, headCache, head, hhead, hheadLe⟩
      · obtain ⟨tail, tailCache, htail, hfinal, _⟩ := runsBelow_bind_left hrest
        simp only [simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hfinal
        rw [← hfinal.2] at htail
        exact ih (fun index => computation index.succ) tailTarget headCache tail htail

section HonestKeygen

variable (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
  (topSecret : TopIndex → ChainIndex → Digest)
  (topBase : TopIndex → Digest → OracleComp HashSpec Randomness)
  (initialCache cache : QueryCache HashSpec)
  (result : Digest × (TopIndex → Option (Randomness × Encoding)))

/-- Every bottom tree runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_bottomTree
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret topSecret topBase : OracleComp HashSpec _)).run
        initialCache))
    (key : TopIndex) :
    RunsBelow (Concrete.treeNode parameter secret treeHeight (Concrete.bottomRootNode key) :
      OracleComp HashSpec Digest) cache := by
  unfold Concrete.honestKeygen at hmem
  obtain ⟨topSigned, signedCache, hsigned, _, hsignedLe⟩ := runsBelow_bind_left hmem
  obtain ⟨beforeCache, afterCache, value, hkey, hafterLe⟩ :=
    runsBelow_sequenceFin _ key initialCache signedCache topSigned hsigned
  obtain ⟨root, rootCache, htree, _, hrootLe⟩ := runsBelow_bind_left hkey
  exact ⟨beforeCache, rootCache, root, htree, hrootLe.trans (hafterLe.trans hsignedLe)⟩

/-- The top tree runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_topTree
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret topSecret topBase : OracleComp HashSpec _)).run
        initialCache)) :
    RunsBelow (Concrete.topTreeNode parameter topSecret treeHeight Concrete.rootNode :
      OracleComp HashSpec Digest) cache := by
  unfold Concrete.honestKeygen at hmem
  obtain ⟨topSigned, signedCache, _, hrest, _⟩ := runsBelow_bind_left hmem
  obtain ⟨root, rootCache, htree, _, hrootLe⟩ := runsBelow_bind_left hrest
  exact ⟨signedCache, rootCache, root, htree, hrootLe⟩

end HonestKeygen

/-- A subtree of a tree runs inside the tree's run. -/
theorem RunsBelow.treeNode_subtree (parameter : PublicParameter)
    (secret : LeafIndex → ChainIndex → Digest) (levels : Nat) (node : MerkleNode)
    (cache : QueryCache HashSpec) :
    ∀ (height : Nat) (root : MerkleNode), height ≤ treeHeight → TreeSubtreeValid height root →
      levels ≤ height → node.val / 2 ^ (height - levels) = root.val →
      RunsBelow (Concrete.treeNode parameter secret height root : OracleComp HashSpec Digest) cache →
      RunsBelow (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) cache := by
  intro height
  induction height with
  | zero =>
      intro root _ _ hle hnode hrun
      obtain rfl : levels = 0 := by omega
      obtain rfl : node = root := Fin.ext (by simpa using hnode)
      exact hrun
  | succ height ih =>
      intro root hheight hvalid hle hnode hrun
      by_cases hsame : levels = height + 1
      · subst levels
        obtain rfl : node = root := Fin.ext (by simpa using hnode)
        exact hrun
      have hlevel : height < treeHeight := by omega
      obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
      rw [Concrete.treeNode_succ_eq] at hmem
      obtain ⟨left, leftCache, hleft, hrest, hleftLe⟩ := runsBelow_bind_left hmem
      obtain ⟨right, rightCache, hright, _, hrightLe⟩ := runsBelow_bind_left hrest
      have hhalf : node.val / 2 ^ (height - levels) / 2 = root.val := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hnode]
        congr 2
        omega
      have hchild (right : Bool) := childNode_val_of_subtreeValid_succ height root right hvalid
      by_cases hparity : node.val / 2 ^ (height - levels) % 2 = 0
      · exact ih (Concrete.childNode root false) (by omega)
          (childNode_subtreeValid height root false hvalid) (by omega)
          (by rw [hchild false]; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
          ⟨beforeCache, leftCache, left, hleft, hleftLe.trans hafter⟩
      · exact ih (Concrete.childNode root true) (by omega)
          (childNode_subtreeValid height root true hvalid) (by omega)
          (by rw [hchild true]; simp only [↓reduceIte]; omega)
          ⟨leftCache, rightCache, right, hright, hrightLe.trans hafter⟩

theorem topChildNode_val (height : Nat) (root : TopNode) (right : Bool)
    (hvalid : (root.val + 1) * 2 ^ (height + 1) ≤ topLifetime) :
    (Concrete.topChildNode root right).val = 2 * root.val + if right then 1 else 0 := by
  rw [Concrete.topChildNode, Concrete.topNodeOfNat]
  apply Nat.mod_eq_of_lt
  rw [pow_succ] at hvalid
  have hpow : 0 < 2 ^ height := pow_pos (by omega) _
  split <;> nlinarith

/-- A subtree of the top tree runs inside the tree's run. -/
theorem RunsBelow.topTreeNode_subtree (parameter : PublicParameter)
    (topSecret : TopIndex → ChainIndex → Digest) (levels : Nat) (node : TopNode)
    (cache : QueryCache HashSpec) :
    ∀ (height : Nat) (root : TopNode), (root.val + 1) * 2 ^ height ≤ topLifetime →
      levels ≤ height → node.val / 2 ^ (height - levels) = root.val →
      RunsBelow (Concrete.topTreeNode parameter topSecret height root : OracleComp HashSpec Digest)
        cache →
      RunsBelow (Concrete.topTreeNode parameter topSecret levels node : OracleComp HashSpec Digest)
        cache := by
  intro height
  induction height with
  | zero =>
      intro root _ hle hnode hrun
      obtain rfl : levels = 0 := by omega
      obtain rfl : node = root := Fin.ext (by simpa using hnode)
      exact hrun
  | succ height ih =>
      intro root hvalid hle hnode hrun
      by_cases hsame : levels = height + 1
      · subst levels
        obtain rfl : node = root := Fin.ext (by simpa using hnode)
        exact hrun
      obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
      rw [Concrete.topTreeNode] at hmem
      obtain ⟨left, leftCache, hleft, hrest, hleftLe⟩ := runsBelow_bind_left hmem
      obtain ⟨right, rightCache, hright, _, hrightLe⟩ := runsBelow_bind_left hrest
      have hhalf : node.val / 2 ^ (height - levels) / 2 = root.val := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ, ← hnode]
        congr 2
        omega
      have hchildValid (right : Bool) :
          ((Concrete.topChildNode root right).val + 1) * 2 ^ height ≤ topLifetime := by
        rw [topChildNode_val height root right hvalid]
        rw [pow_succ] at hvalid
        have hpow : 0 < 2 ^ height := pow_pos (by omega) _
        split <;> nlinarith
      by_cases hparity : node.val / 2 ^ (height - levels) % 2 = 0
      · exact ih (Concrete.topChildNode root false) (hchildValid false) (by omega)
          (by rw [topChildNode_val height root false hvalid]; simp only [Bool.false_eq_true,
            ↓reduceIte]; omega)
          ⟨beforeCache, leftCache, left, hleft, hleftLe.trans hafter⟩
      · exact ih (Concrete.topChildNode root true) (hchildValid true) (by omega)
          (by rw [topChildNode_val height root true hvalid]; simp only [↓reduceIte]; omega)
          ⟨leftCache, rightCache, right, hright, hrightLe.trans hafter⟩

/-- A prefix of a chain walk runs inside the walk's run. -/
theorem RunsBelow.keyChainWalk_prefix {parameter : PublicParameter} {key : ChainKey}
    {chain : ChainIndex} {position : Nat} {value : Digest} {cache : QueryCache HashSpec}
    {steps : Nat} (prefixSteps : Nat) (hprefix : prefixSteps ≤ steps)
    (hrun : RunsBelow (Concrete.keyChainWalk parameter key chain position steps value :
      OracleComp HashSpec Digest) cache) :
    RunsBelow (Concrete.keyChainWalk parameter key chain position prefixSteps value :
      OracleComp HashSpec Digest) cache := by
  induction steps with
  | zero =>
      obtain rfl : prefixSteps = 0 := by omega
      exact hrun
  | succ steps ih =>
      by_cases hsame : prefixSteps = steps + 1
      · subst hsame
        exact hrun
      obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
      rw [Concrete.keyChainWalk] at hmem
      obtain ⟨previous, middleCache, hprevious, _, hmiddleLe⟩ := runsBelow_bind_left hmem
      exact ih (by omega) ⟨beforeCache, middleCache, previous, hprevious, hmiddleLe.trans hafter⟩

section HonestKeygen

variable {parameter : PublicParameter} {secret : LeafIndex → ChainIndex → Digest}
  {topSecret : TopIndex → ChainIndex → Digest}
  {topBase : TopIndex → Digest → OracleComp HashSpec Randomness}
  {initialCache cache : QueryCache HashSpec}
  {result : Digest × (TopIndex → Option (Randomness × Encoding))}

/-- Every bottom subtree below the roots runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_treeNode
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret topSecret topBase : OracleComp HashSpec _)).run
        initialCache))
    (levels : Nat) (node : MerkleNode) (hlevels : levels ≤ treeHeight)
    (hvalid : TreeSubtreeValid levels node) :
    RunsBelow (Concrete.treeNode parameter secret levels node : OracleComp HashSpec Digest) cache := by
  have hkey : node.val / 2 ^ (treeHeight - levels) < topLifetime := by
    unfold TreeSubtreeValid at hvalid
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega) _)]
    have hsplit : lifetime = topLifetime * 2 ^ (treeHeight - levels) * 2 ^ levels := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlevels]
      simp [lifetime, topLifetime, treeHeight]
    have hbound := hvalid.trans_eq hsplit
    have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
    nlinarith
  exact RunsBelow.treeNode_subtree parameter secret levels node cache treeHeight
    (Concrete.bottomRootNode ⟨_, hkey⟩) le_rfl (treeSubtreeValid_bottomRootNode _) hlevels rfl
    (honestKeygen_runsBelow_bottomTree parameter secret topSecret topBase initialCache cache result
      hmem _)

/-- Every top subtree runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_topTreeNode
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret topSecret topBase : OracleComp HashSpec _)).run
        initialCache))
    (levels : Nat) (node : TopNode) (hlevels : levels ≤ treeHeight)
    (hnode : node.val < 2 ^ (treeHeight - levels)) :
    RunsBelow (Concrete.topTreeNode parameter topSecret levels node : OracleComp HashSpec Digest)
      cache :=
  RunsBelow.topTreeNode_subtree parameter topSecret levels node cache treeHeight Concrete.rootNode
    (by simp [Concrete.rootNode, topLifetime]) hlevels
    (by simp [Concrete.rootNode, Nat.div_eq_of_lt hnode])
    (honestKeygen_runsBelow_topTree parameter secret topSecret topBase initialCache cache result hmem)

/-- Every bottom chain walk from its start runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_chainWalk
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret topSecret topBase : OracleComp HashSpec _)).run
        initialCache))
    (leafIndex : LeafIndex) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    RunsBelow (Concrete.chainWalk parameter leafIndex chain 0 steps (secret leafIndex chain) :
      OracleComp HashSpec Digest) cache := by
  obtain ⟨beforeCache, afterCache, leaf, hleaf, hafter⟩ :=
    honestKeygen_runsBelow_treeNode hmem 0 leafIndex (by omega) (by
      have := leafIndex.isLt
      simp only [TreeSubtreeValid, pow_zero, mul_one]
      omega)
  rw [Concrete.treeNode_zero_eq, Concrete.leafAt] at hleaf
  obtain ⟨endpoints, endpointsCache, hendpoints, _, hendpointsLe⟩ := runsBelow_bind_left hleaf
  unfold Concrete.oneTimePublicKey at hendpoints
  rw [← Concrete.keyChainWalk_inl]
  refine RunsBelow.keyChainWalk_prefix steps hsteps ?_
  rw [Concrete.keyChainWalk_inl]
  exact (runsBelow_sequenceFin _ chain beforeCache endpointsCache endpoints hendpoints).mono
    (hendpointsLe.trans hafter)

/-- Every top chain walk from its start runs inside key generation's honest computation. -/
theorem honestKeygen_runsBelow_topChainWalk
    (hmem : (result, cache) ∈ support ((simulateQ randomOracle
      (Concrete.honestKeygen parameter secret topSecret topBase : OracleComp HashSpec _)).run
        initialCache))
    (key : TopIndex) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    RunsBelow (Concrete.topChainWalk parameter key chain 0 steps (topSecret key chain) :
      OracleComp HashSpec Digest) cache := by
  obtain ⟨beforeCache, afterCache, leaf, hleaf, hafter⟩ :=
    honestKeygen_runsBelow_topTreeNode hmem 0 key (by omega) (by rw [Nat.sub_zero]; exact key.isLt)
  rw [Concrete.topTreeNode, Concrete.topLeafAt] at hleaf
  obtain ⟨endpoints, endpointsCache, hendpoints, _, hendpointsLe⟩ := runsBelow_bind_left hleaf
  unfold Concrete.topOneTimePublicKey at hendpoints
  rw [← Concrete.keyChainWalk_inr]
  refine RunsBelow.keyChainWalk_prefix steps hsteps ?_
  rw [Concrete.keyChainWalk_inr]
  exact (runsBelow_sequenceFin _ chain beforeCache endpointsCache endpoints hendpoints).mono
    (hendpointsLe.trans hafter)

end HonestKeygen

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/MerkleQueryBound.lean
section

@[expose] public section

/-!
# Key generation queries each bottom Merkle address at most once

A bottom tree queries a Merkle address once if the address lies inside it (`MerkleAddressInSubtree`)
and never otherwise (`Concrete.treeNode_queryBound_merkleAddress`). The bottom trees are disjoint
and the top layer queries no bottom address, so honest key generation queries each bottom Merkle
address at most once (`Concrete.rootTree_queryBound_merkleAddress`), and its final cache holds at
most one input at each (`Concrete.CacheReplay.rootTree_cache_unique_merkleAddress`).
-/

namespace XmssSecurity

def MerkleAddressInSubtree (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (levels : Nat) (node : MerkleNode) : Prop :=
  targetLevel.val < levels ∧
    TreeCovers (levels - (targetLevel.val + 1)) node targetNode

instance (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (levels : Nat) (node : MerkleNode) :
    Decidable (MerkleAddressInSubtree targetLevel targetNode levels node) := by
  unfold MerkleAddressInSubtree
  infer_instance

theorem treeSubtreeValid_mono {small large : Nat} {node : MerkleNode}
    (hle : small ≤ large) (hvalid : TreeSubtreeValid large node) :
    TreeSubtreeValid small node := by
  unfold TreeSubtreeValid at hvalid ⊢
  have hpow : 2 ^ small ≤ 2 ^ large := Nat.pow_le_pow_right (by omega) hle
  nlinarith

theorem treeCovers_zero_iff (left right : MerkleNode) :
    TreeCovers 0 left right ↔ left = right := by
  constructor
  · intro h
    apply Fin.ext
    unfold TreeCovers at h
    simp only [pow_zero, mul_one] at h
    omega
  · rintro rfl
    unfold TreeCovers
    simp

theorem treeCovers_unique {levels : Nat} {left right leafIndex : MerkleNode}
    (hleft : TreeCovers levels left leafIndex) (hright : TreeCovers levels right leafIndex) :
    left = right := by
  unfold TreeCovers at hleft hright
  apply Fin.ext
  rw [← Nat.div_eq_of_lt_le hleft.1 hleft.2, ← Nat.div_eq_of_lt_le hright.1 hright.2]

theorem merkleAddressInSubtree_step_sum
    (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (levels : Nat) (node : MerkleNode) (hlevel : levels < treeHeight)
    (hvalid : TreeSubtreeValid (levels + 1) node) :
    (if MerkleAddressInSubtree targetLevel targetNode levels
          (Concrete.childNode node false) then 1 else 0) +
        ((if MerkleAddressInSubtree targetLevel targetNode levels
          (Concrete.childNode node true) then 1 else 0) +
          if HashDomain.merkle ⟨levels, hlevel⟩ node =
            .merkle targetLevel targetNode then 1 else 0) =
      if MerkleAddressInSubtree targetLevel targetNode (levels + 1) node then 1 else 0 := by
  by_cases hlt : targetLevel.val < levels
  · have hparentLt : targetLevel.val < levels + 1 := by omega
    have hexponent : levels + 1 - (targetLevel.val + 1) =
        (levels - (targetLevel.val + 1)) + 1 := by omega
    have hsmall : (levels - (targetLevel.val + 1)) + 1 ≤ levels + 1 := by omega
    have hpartition := treeCovers_children_sum
      (levels - (targetLevel.val + 1)) node targetNode
      (treeSubtreeValid_mono hsmall hvalid)
    have hdomain : HashDomain.merkle ⟨levels, hlevel⟩ node ≠
        .merkle targetLevel targetNode := by
      intro heq
      have hlevelEq := congrArg Fin.val (HashDomain.merkle.inj heq).1
      simp only at hlevelEq
      omega
    unfold MerkleAddressInSubtree
    simp only [hlt, hparentLt, true_and, hdomain, ite_false, add_zero]
    rw [hexponent]
    exact hpartition
  · by_cases heq : targetLevel.val = levels
    · have hlevelEq : targetLevel = ⟨levels, hlevel⟩ := by
        apply Fin.ext
        exact heq
      subst targetLevel
      simp only [MerkleAddressInSubtree, lt_self_iff_false, false_and, ite_false,
        Nat.lt_succ_self, true_and, Nat.sub_self, treeCovers_zero_iff,
        HashDomain.merkle.injEq]
      simp
    · have habove : levels < targetLevel.val := by omega
      have hnotParent : ¬targetLevel.val < levels + 1 := by omega
      have hdomain : HashDomain.merkle ⟨levels, hlevel⟩ node ≠
          .merkle targetLevel targetNode := by
        intro hsame
        have hlevelEq := congrArg Fin.val (HashDomain.merkle.inj hsame).1
        simp only at hlevelEq
        omega
      simp [MerkleAddressInSubtree, hlt, hnotParent, hdomain]

open OracleComp OracleSpec

theorem Concrete.treeNode_queryBound_merkleAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node) :
    (Concrete.treeNode parameter secret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.merkle targetLevel targetNode))
        (if MerkleAddressInSubtree targetLevel targetNode levels node then 1 else 0) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.treeNode_zero_eq]
      simpa [MerkleAddressInSubtree] using
        Concrete.leafAt_queryBound_zero_merkleAddress parameter secret node
          targetLevel targetNode
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      have hleft := ih (Concrete.childNode node false)
        (Nat.le_of_succ_le hlevels) hleftValid
      have hright := ih (Concrete.childNode node true)
        (Nat.le_of_succ_le hlevels) hrightValid
      rw [Concrete.treeNode_succ_eq]
      have hcontinuation (left : Digest) :
          (do
            let right ← Concrete.treeNode parameter secret levels
              (Concrete.childNode node true)
            Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
            OracleComp HashSpec Digest).IsQueryBoundP
              (AtHashAddress parameter (.merkle targetLevel targetNode))
              ((if MerkleAddressInSubtree targetLevel targetNode levels
                  (Concrete.childNode node true) then 1 else 0) +
                if HashDomain.merkle ⟨levels, hlevel⟩ node =
                  .merkle targetLevel targetNode then 1 else 0) := by
        refine OracleComp.isQueryBoundP_bind hright ?_
        intro right _
        by_cases heq : HashDomain.merkle ⟨levels, hlevel⟩ node =
            .merkle targetLevel targetNode
        · simp only [heq, ite_eq_left]
          obtain ⟨hlevelEq, hnodeEq⟩ := HashDomain.merkle.inj heq
          subst targetLevel
          subst targetNode
          exact Concrete.tweakableHash_queryBound_atAddress parameter
            (.merkle ⟨levels, hlevel⟩ node) (Concrete.nodePayload left right)
        · simp only [heq, ite_false]
          exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
            (.merkle targetLevel targetNode) (.merkle ⟨levels, hlevel⟩ node)
            (Concrete.nodePayload left right) heq
      have hall := OracleComp.isQueryBoundP_bind hleft
        (fun left _ => hcontinuation left)
      simpa only [hlevel, ↓reduceDIte,
        merkleAddressInSubtree_step_sum targetLevel targetNode levels node hlevel hvalid]
        using hall

theorem Concrete.rootTree_queryBound_merkleAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (targetLevel : MerkleLevel) (targetNode : MerkleNode) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP
        (AtHashAddress parameter (.merkle targetLevel targetNode)) 1 := by
  have hbound (key : TopIndex) := Concrete.treeNode_queryBound_merkleAddress parameter secret
    targetLevel targetNode treeHeight (Concrete.bottomRootNode key) le_rfl
    (treeSubtreeValid_bottomRootNode key)
  have htop := rejectsTop_atHashAddress parameter (.merkle targetLevel targetNode) rfl
  by_cases hex : ∃ key, MerkleAddressInSubtree targetLevel targetNode treeHeight
      (Concrete.bottomRootNode key)
  · obtain ⟨target, htarget⟩ := hex
    refine Concrete.honestKeygen_queryBound_one parameter _ secret topSecret _ target htop
      (fun _ _ => by simp) (by simpa [htarget] using hbound target) fun key hne => ?_
    have hnot : ¬ MerkleAddressInSubtree targetLevel targetNode treeHeight
        (Concrete.bottomRootNode key) := fun hkey => hne (by
      have := treeCovers_unique hkey.2 htarget.2
      exact Fin.ext (by simpa [Concrete.bottomRootNode] using this))
    simpa [hnot] using hbound key
  · simp only [not_exists] at hex
    exact (Concrete.honestKeygen_queryBound_of_bottomTrees parameter _ secret topSecret _
      (fun _ => 0) 0 htop (fun _ _ => by simp) (fun key => by simpa [hex key] using hbound key)
      fun computation h => Concrete.sequenceFin_queryBound_zero computation _ h).mono (by omega)


theorem Concrete.CacheReplay.rootTree_cache_unique_merkleAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (root : Digest × (TopIndex → Option (Randomness × Encoding))) (cache : QueryCache HashSpec)
    (hmem : (root, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅))
    (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress parameter (.merkle targetLevel targetNode) left)
    (hrightP : AtHashAddress parameter (.merkle targetLevel targetNode) right)
    (hleft : cache left = some leftOutput)
    (hright : cache right = some rightOutput) :
    left = right :=
  Concrete.CacheReplay.cache_unique_of_query_bound_one
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _)
    (AtHashAddress parameter (.merkle targetLevel targetNode)) ∅ cache root
    (Concrete.rootTree_queryBound_merkleAddress parameter secret topSecret topBase targetLevel targetNode)
    (by simp) hmem left right leftOutput rightOutput hleftP hrightP hleft hright

end XmssSecurity
end

end

-- XmssSecurity/Proof/KeygenCache.lean
section

@[expose] public section

/-!
# The cache key generation leaves

The cache of the lazy key generation `Concrete.keygen` is one that `Concrete.honestKeygen` leaves
from an empty cache (`Concrete.keygen_support_rootTree`). Hence it holds at most one input per
leaf, chain and Merkle address (`Concrete.keygen_cache_unique_leafAddress`,
`Concrete.keygen_cache_unique_chainAddress`, `Concrete.keygen_cache_unique_merkleAddress`) and no
bottom encoding input (`Concrete.keygen_cache_none_encodingInput`).
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem Concrete.keygen_support_rootTree
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅)) :
    ∃ (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
      (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
      (result : Digest × (TopIndex → Option (Randomness × Encoding))),
      keyResult.1 = (⟨result.1, parameter⟩,
        SecretKey.withoutPrecomputation parameter secret topSecret result.2) ∧
      (result, keyResult.2) ∈ support
        ((simulateQ randomOracle
          (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
            OracleComp HashSpec _)).run ∅) := by
  unfold Concrete.keygen at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨parameter, parameterCache⟩, hparameter, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨secret, secretCache⟩, hsecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨topSecret, topSecretCache⟩, htopSecret, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨topBase, topBaseCache⟩, htopBase, hmem⟩ := hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨result, resultCache⟩, hresult, hout⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hout
  cases hout
  have h1 : parameterCache = ∅ :=
    xmssRom_lift_probComp_cache_eq Concrete.samplePublicParameter ∅ (parameter, parameterCache) hparameter
  have h2 : secretCache = parameterCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleSecret parameterCache (secret, secretCache) hsecret
  have h3 : topSecretCache = secretCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleTopSecret secretCache (topSecret, topSecretCache) htopSecret
  have h4 : topBaseCache = topSecretCache :=
    xmssRom_lift_probComp_cache_eq Concrete.sampleTopBase topSecretCache (topBase, topBaseCache) htopBase
  let honest : OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
    Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key))
  have hroute :
      simulateQ romImpl (liftM honest) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest := by
    simp only [romImpl]
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)) honest
  rw [hroute, h4, h3, h2, h1] at hresult
  exact ⟨parameter, secret, topSecret, topBase, result, rfl, hresult⟩

/-- Key generation's honest computation queries no bottom encoding input. -/
theorem Concrete.honestKeygen_queryBound_zero_encodingAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (targetLeafIndex : LeafIndex) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP
        (AtHashAddress parameter (.encoding targetLeafIndex)) 0 :=
  Concrete.honestKeygen_queryBound_zero parameter _ secret topSecret _
    (rejectsTop_atHashAddress parameter _ rfl)
    (fun domain payload _ hne hat => hne targetLeafIndex
      ((atHashAddress_tweakableHashInput_iff parameter _ domain payload).1 hat))
    fun _ _ => by simp

theorem Concrete.keygen_cache_unique_leafAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetLeafIndex : LeafIndex) (left right : HashInput)
    (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter (.leaf targetLeafIndex) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter (.leaf targetLeafIndex) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hleftP hrightP
  exact Concrete.CacheReplay.rootTree_cache_unique_leafAddress parameter secret topSecret topBase root
    keyResult.2 hroot targetLeafIndex left right leftOutput rightOutput
    hleftP hrightP hleft hright

theorem Concrete.keygen_cache_unique_chainAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetLeafIndex : LeafIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter
      (.chain targetLeafIndex targetChain targetStep) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter
      (.chain targetLeafIndex targetChain targetStep) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hleftP hrightP
  exact Concrete.CacheReplay.rootTree_cache_unique_chainAddress parameter secret topSecret topBase root
    keyResult.2 hroot targetLeafIndex targetChain targetStep left right leftOutput rightOutput
    hleftP hrightP hleft hright

theorem Concrete.keygen_cache_unique_merkleAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter
      (.merkle targetLevel targetNode) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter
      (.merkle targetLevel targetNode) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey] at hleftP hrightP
  exact Concrete.CacheReplay.rootTree_cache_unique_merkleAddress parameter secret topSecret topBase root
    keyResult.2 hroot targetLevel targetNode left right leftOutput rightOutput
    hleftP hrightP hleft hright

/-- Key generation evaluates only chain, leaf, and Merkle domains, so its cache contains no encoding input. -/
theorem Concrete.keygen_cache_none_encodingInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (targetLeafIndex : LeafIndex) (targetInput : Message × Randomness) :
    keyResult.2
      (Concrete.CacheView.encodingInput keyResult.1.2.parameter targetLeafIndex targetInput) =
        none := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey]
  apply Concrete.CacheReplay.cache_none_of_zero_query_bound
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _)
    (Concrete.CacheView.encodingInput parameter targetLeafIndex targetInput)
    ∅ keyResult.2 root
  · exact (Concrete.honestKeygen_queryBound_zero_encodingAddress parameter secret topSecret topBase
      targetLeafIndex).of_imp (by
        intro input hinput
        subst input
        rw [Concrete.CacheView.encodingInput]
        exact atHashAddress_tweakableHashInput_iff parameter
          (.encoding targetLeafIndex) (.encoding targetLeafIndex) _ |>.2 rfl)
  · simp
  · exact hroot

end XmssSecurity
end

end

-- XmssSecurity/Proof/QueryPresence.lean
section

@[expose] public section

/-!
# Leaf queries cached by key generation and verification

A lazy random-oracle run of a leaf, a bottom tree or the root tree caches the leaf input of every
leaf it covers, and its replayed WOTS public keys stay the same in every larger cache. So key
generation caches the honest leaf input at every leaf index (`Concrete.keygen_cache_has_leafInput`)
and no other leaf input there (`Concrete.keygen_cache_leafInput_eq_none_of_ne`). After a successful
verification, every larger cache replays its message digest to an encoding and holds the leaf input
recovered from it (`verify_true_leaf_query_cached_in_largerCache`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

theorem tweakableHash_query_cached
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput)
    (initialCache finalCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, finalCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.tweakableHash parameter domain payload :
          OracleComp HashSpec Digest)).run initialCache)) :
    ∃ output, finalCache (tweakableHashInput parameter domain payload) = some output ∧
      digest = truncateHash output := by
  unfold Concrete.tweakableHash Concrete.oracleHash at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨output, middleCache⟩, hquery, hrest⟩ := hmem
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hrest
  cases hrest
  exact ⟨output, randomOracle_query_caches _ _ _ _ (by simpa using hquery), rfl⟩

theorem leafAt_query_cached_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest)).run
          initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output,
      largerCache (Concrete.CacheView.leafInput parameter leafIndex
        (oneTimePublicKey largerCache parameter secret leafIndex)) = some output := by
  unfold Concrete.leafAt at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨endpoints, middleCache⟩, honeTime, hleaf⟩ := hmem
  obtain ⟨output, hcached, _hdigest⟩ := tweakableHash_query_cached parameter
    (.leaf leafIndex) (Concrete.leafPayload endpoints) middleCache resultCache digest hleaf
  have hmiddleLe : middleCache ≤ resultCache :=
    randomOracle_cache_le (Concrete.leafHash parameter leafIndex endpoints :
      OracleComp HashSpec Digest) middleCache (digest, resultCache) hleaf
  have hendpoints := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.oneTimePublicKey parameter secret leafIndex :
      OracleComp HashSpec (ChainIndex → Digest)) initialCache middleCache largerCache
      endpoints honeTime (hmiddleLe.trans hle)
  rw [eval_oneTimePublicKey] at hendpoints
  refine ⟨output, ?_⟩
  rw [hendpoints]
  exact hle hcached

theorem treeNode_leaf_query_cached_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node)
    (hcover : TreeCovers levels node leafIndex)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.treeNode parameter secret levels node :
          OracleComp HashSpec Digest)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output,
      largerCache (Concrete.CacheView.leafInput parameter leafIndex
        (oneTimePublicKey largerCache parameter secret leafIndex)) = some output := by
  induction levels generalizing node initialCache resultCache digest with
  | zero =>
      have hnode : node = leafIndex := treeCovers_zero_iff node leafIndex |>.mp hcover
      subst node
      rw [Concrete.treeNode_zero_eq] at hmem
      exact leafAt_query_cached_in_largerCache parameter secret leafIndex initialCache
        resultCache largerCache digest hmem hle
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      rw [Concrete.treeNode_succ_eq, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨left, leftCache⟩, hleft, hrest⟩ := hmem
      have hrestAll := hrest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
      obtain ⟨⟨right, rightCache⟩, hright, hnode⟩ := hrest
      have hpartition := treeCovers_children_sum levels node leafIndex hvalid
      rw [ite_eq_left hcover] at hpartition
      by_cases hleftCover : TreeCovers levels (Concrete.childNode node false) leafIndex
      · have hleftLe : leftCache ≤ resultCache :=
          randomOracle_cache_le
            (do
              let right ← Concrete.treeNode parameter secret levels
                (Concrete.childNode node true)
              Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            leftCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hrestAll)
        exact ih (Concrete.childNode node false) (Nat.le_of_succ_le hlevels)
          hleftValid hleftCover initialCache leftCache left hleft (hleftLe.trans hle)
      · have hrightCover : TreeCovers levels (Concrete.childNode node true) leafIndex := by
          by_contra hrightCover
          simp only [hleftCover, hrightCover, ite_false, zero_add] at hpartition
          omega
        have hrightLe : rightCache ≤ resultCache :=
          randomOracle_cache_le
            (Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            rightCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hnode)
        exact ih (Concrete.childNode node true) (Nat.le_of_succ_le hlevels)
          hrightValid hrightCover leftCache rightCache right hright (hrightLe.trans hle)

theorem rootTree_leaf_query_cached
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness) (leafIndex : LeafIndex)
    (root : Digest × (TopIndex → Option (Randomness × Encoding))) (cache : QueryCache HashSpec)
    (hmem : (root, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅)) :
    ∃ output,
      cache (Concrete.CacheView.leafInput parameter leafIndex
        (oneTimePublicKey cache parameter secret leafIndex)) = some output := by
  obtain ⟨beforeCache, afterCache, digest, htree, hafter⟩ :=
    honestKeygen_runsBelow_bottomTree parameter secret topSecret _ ∅ cache root hmem
      (topKeyOf leafIndex)
  exact treeNode_leaf_query_cached_in_largerCache parameter secret leafIndex treeHeight _ le_rfl
    (treeSubtreeValid_bottomRootNode _) ((treeCovers_bottomRootNode_iff _ _).2 rfl) beforeCache
    afterCache cache digest htree hafter

end XmssSecurity.Concrete.CacheReplay

namespace XmssSecurity.Concrete.CacheReplay

/-- Replaying a WOTS public key after its leaf computation is stable in every larger cache. -/
theorem leafAt_oneTimePublicKey_eq_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.leafAt parameter secret leafIndex : OracleComp HashSpec Digest)).run
          initialCache))
    (hle : resultCache ≤ largerCache) :
    oneTimePublicKey resultCache parameter secret leafIndex =
      oneTimePublicKey largerCache parameter secret leafIndex := by
  unfold Concrete.leafAt at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨endpoints, middleCache⟩, honeTime, hleaf⟩ := hmem
  have hmiddleLe : middleCache ≤ resultCache :=
    randomOracle_cache_le (Concrete.leafHash parameter leafIndex endpoints :
      OracleComp HashSpec Digest) middleCache (digest, resultCache) hleaf
  have hresult := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.oneTimePublicKey parameter secret leafIndex :
      OracleComp HashSpec (ChainIndex → Digest)) initialCache middleCache resultCache
      endpoints honeTime hmiddleLe
  have hlarger := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.oneTimePublicKey parameter secret leafIndex :
      OracleComp HashSpec (ChainIndex → Digest)) initialCache middleCache largerCache
      endpoints honeTime (hmiddleLe.trans hle)
  rw [eval_oneTimePublicKey] at hresult hlarger
  exact hresult.trans hlarger.symm

/-- Replaying a covered leafIndex's WOTS public key is stable after the surrounding tree computation. -/
theorem treeNode_oneTimePublicKey_eq_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest) (leafIndex : LeafIndex)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node)
    (hcover : TreeCovers levels node leafIndex)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.treeNode parameter secret levels node :
          OracleComp HashSpec Digest)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    oneTimePublicKey resultCache parameter secret leafIndex =
      oneTimePublicKey largerCache parameter secret leafIndex := by
  induction levels generalizing node initialCache resultCache largerCache digest with
  | zero =>
      have hnode : node = leafIndex := treeCovers_zero_iff node leafIndex |>.mp hcover
      subst node
      rw [Concrete.treeNode_zero_eq] at hmem
      exact leafAt_oneTimePublicKey_eq_in_largerCache parameter secret leafIndex initialCache
        resultCache largerCache digest hmem hle
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      rw [Concrete.treeNode_succ_eq, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨left, leftCache⟩, hleft, hrest⟩ := hmem
      have hrestAll := hrest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
      obtain ⟨⟨right, rightCache⟩, hright, hnode⟩ := hrest
      have hpartition := treeCovers_children_sum levels node leafIndex hvalid
      rw [ite_eq_left hcover] at hpartition
      by_cases hleftCover : TreeCovers levels (Concrete.childNode node false) leafIndex
      · have hleftLe : leftCache ≤ resultCache :=
          randomOracle_cache_le
            (do
              let right ← Concrete.treeNode parameter secret levels
                (Concrete.childNode node true)
              Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            leftCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hrestAll)
        have hresult := ih (Concrete.childNode node false)
          (Nat.le_of_succ_le hlevels) hleftValid hleftCover initialCache leftCache
          resultCache left hleft hleftLe
        have hlarger := ih (Concrete.childNode node false)
          (Nat.le_of_succ_le hlevels) hleftValid hleftCover initialCache leftCache
          largerCache left hleft (hleftLe.trans hle)
        exact hresult.symm.trans hlarger
      · have hrightCover : TreeCovers levels (Concrete.childNode node true) leafIndex := by
          by_contra hrightCover
          simp only [hleftCover, hrightCover, ite_false, zero_add] at hpartition
          omega
        have hrightLe : rightCache ≤ resultCache :=
          randomOracle_cache_le
            (Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            rightCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hnode)
        have hresult := ih (Concrete.childNode node true)
          (Nat.le_of_succ_le hlevels) hrightValid hrightCover leftCache rightCache
          resultCache right hright hrightLe
        have hlarger := ih (Concrete.childNode node true)
          (Nat.le_of_succ_le hlevels) hrightValid hrightCover leftCache rightCache
          largerCache right hright (hrightLe.trans hle)
        exact hresult.symm.trans hlarger

/-- Every WOTS public key replay is stable after a complete root-tree computation. -/
theorem rootTree_oneTimePublicKey_eq_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness) (leafIndex : LeafIndex)
    (root : Digest × (TopIndex → Option (Randomness × Encoding))) (cache largerCache : QueryCache HashSpec)
    (hmem : (root, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅))
    (hle : cache ≤ largerCache) :
    oneTimePublicKey cache parameter secret leafIndex =
      oneTimePublicKey largerCache parameter secret leafIndex := by
  obtain ⟨beforeCache, afterCache, digest, htree, hafter⟩ :=
    honestKeygen_runsBelow_bottomTree parameter secret topSecret _ ∅ cache root hmem
      (topKeyOf leafIndex)
  have hstable (largerCache : QueryCache HashSpec) (hle : afterCache ≤ largerCache) :=
    treeNode_oneTimePublicKey_eq_in_largerCache parameter secret leafIndex treeHeight _ le_rfl
      (treeSubtreeValid_bottomRootNode _) ((treeCovers_bottomRootNode_iff _ _).2 rfl) beforeCache
      afterCache largerCache digest htree hle
  exact (hstable cache hafter).symm.trans (hstable largerCache (hafter.trans hle))

end XmssSecurity.Concrete.CacheReplay

namespace XmssSecurity

/-- Key generation fixes every honest WOTS public key in all later cache extensions. -/
theorem Concrete.keygen_oneTimePublicKey_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (leafIndex : LeafIndex) :
    Concrete.CacheReplay.oneTimePublicKey keyResult.2 keyResult.1.2.parameter
        keyResult.1.2.chainStart leafIndex =
      Concrete.CacheReplay.oneTimePublicKey largerCache keyResult.1.2.parameter
        keyResult.1.2.chainStart leafIndex := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey]
  exact Concrete.CacheReplay.rootTree_oneTimePublicKey_eq_in_largerCache
    parameter secret topSecret topBase leafIndex root keyResult.2 largerCache hroot hle

end XmssSecurity

namespace XmssSecurity

/-- Every supported key generation caches the honest leaf input for every leaf index. -/
theorem Concrete.keygen_cache_has_leafInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (leafIndex : LeafIndex) :
    ∃ output,
      keyResult.2 (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex
        (Concrete.CacheReplay.oneTimePublicKey keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart leafIndex)) = some output := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey]
  exact Concrete.CacheReplay.rootTree_leaf_query_cached parameter secret topSecret topBase leafIndex root
    keyResult.2 hroot

/-- A distinct leaf payload at the same leaf index is absent immediately after key generation. -/
theorem Concrete.keygen_cache_leafInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (leafIndex : LeafIndex) (endpoints : ChainIndex → Digest)
    (hne : endpoints ≠ Concrete.CacheReplay.oneTimePublicKey keyResult.2
      keyResult.1.2.parameter keyResult.1.2.chainStart leafIndex) :
    keyResult.2 (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex endpoints) = none := by
  obtain ⟨honestOutput, hhonest⟩ := Concrete.keygen_cache_has_leafInput keyResult hmem leafIndex
  cases hforged : keyResult.2
      (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex endpoints) with
  | none => rfl
  | some forgedOutput =>
      exfalso
      apply hne
      apply Concrete.CacheView.leafInput_injective keyResult.1.2.parameter leafIndex
      apply Concrete.keygen_cache_unique_leafAddress keyResult hmem leafIndex
        (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex endpoints)
        (Concrete.CacheView.leafInput keyResult.1.2.parameter leafIndex
          (Concrete.CacheReplay.oneTimePublicKey keyResult.2 keyResult.1.2.parameter
            keyResult.1.2.chainStart leafIndex))
        forgedOutput honestOutput
      · simp [Concrete.CacheView.leafInput]
      · simp [Concrete.CacheView.leafInput]
      · exact hforged
      · exact hhonest

end XmssSecurity

namespace XmssSecurity.Concrete.CacheReplay

/-- A supported successful verification caches its exact recovered leaf input in every later cache. -/
theorem verify_true_leaf_query_cached_in_largerCache
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ encoding output,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash largerCache publicKey.parameter leafIndex
          (message, signature.randomness)) = some encoding ∧
      largerCache (Concrete.CacheView.leafInput publicKey.parameter leafIndex
        (XmssSecurity.recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep largerCache publicKey.parameter leafIndex chain)
          encoding signature.chainValue)) = some output := by
  unfold Concrete.verify at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨digest, digestCache⟩, hdigest, hafterDigest⟩ := hmem
  cases hdecode : TargetSum.decodeDigest digest with
  | none =>
      simp only [hdecode, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq, Bool.true_eq_false] at hafterDigest
      exact hafterDigest.1.elim
  | some encoding =>
      simp only [hdecode] at hafterDigest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hafterDigest
      obtain ⟨⟨endpoints, endpointsCache⟩, hendpoints, hafterEndpoints⟩ := hafterDigest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hafterEndpoints
      obtain ⟨⟨leaf, leafCache⟩, hleaf, hafterLeaf⟩ := hafterEndpoints
      have hrestLe : leafCache ≤ resultCache :=
        randomOracle_cache_le
          (Concrete.verifyAfterLeaf publicKey leafIndex signature leaf :
            OracleComp HashSpec Bool)
          leafCache (true, resultCache) hafterLeaf
      have hleafResultLe : endpointsCache ≤ leafCache :=
        randomOracle_cache_le (Concrete.leafHash publicKey.parameter leafIndex endpoints :
          OracleComp HashSpec Digest) endpointsCache (leaf, leafCache) hleaf
      have hendpointsLe : endpointsCache ≤ largerCache :=
        hleafResultLe.trans (hrestLe.trans hle)
      obtain ⟨output, hleafCached, _⟩ := tweakableHash_query_cached publicKey.parameter
        (.leaf leafIndex) (Concrete.leafPayload endpoints) endpointsCache leafCache leaf hleaf
      have hleafLe : leafCache ≤ largerCache :=
        hrestLe.trans hle
      have hendpointsEval := eval_answerFn_largerCache_eq_of_mem_support
        (Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature :
          OracleComp HashSpec (ChainIndex → Digest)) digestCache endpointsCache largerCache
        endpoints hendpoints hendpointsLe
      rw [eval_recoverEndpoints] at hendpointsEval
      have hdigestCacheLe : digestCache ≤ largerCache := by
        have hrecoverLe : digestCache ≤ endpointsCache :=
          randomOracle_cache_le
            (Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature :
              OracleComp HashSpec (ChainIndex → Digest))
            digestCache (endpoints, endpointsCache) hendpoints
        exact hrecoverLe.trans hendpointsLe
      have hdigestEval := eval_answerFn_largerCache_eq_of_mem_support
        (Concrete.encodingHash publicKey.parameter leafIndex message signature.randomness :
          OracleComp HashSpec Digest) initialCache digestCache largerCache digest hdigest
          hdigestCacheLe
      rw [eval_encodingHash] at hdigestEval
      refine ⟨encoding, output, ?_, ?_⟩
      · rw [hdigestEval]
        exact hdecode
      · rw [hendpointsEval]
        exact hleafLe hleafCached

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/CappedDetailedQueryPresence.lean
section

@[expose] public section

/-!
# A verified forgery's leaf input is cached

In every execution of `detailedGameWithCache` whose forgery verifies, the forgery's digest decodes
to an encoding and the final cache holds the leaf input of the endpoints recovered from the forged
chain values (`capped_detailed_execution_verified_leaf_cached`, and
`capped_detailed_execution_verified_leaf_cached_as` for a given decoding). `CappedLeafOrientation`
uses it.
-/

open OracleComp OracleSpec

namespace XmssSecurity

theorem capped_detailed_execution_verified_leaf_cached
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hmem : execution ∈ support (detailedGameWithCache Concrete.scheme adversary))
    (hverified : execution.1.verified = true) :
    ∃ encoding output,
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
          execution.1.forgery.leafIndex
          (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
          some encoding ∧
      execution.2
        (Concrete.CacheView.leafInput execution.1.secretKey.parameter
          execution.1.forgery.leafIndex
          (recoveredEndpoints
            (fun chain => Concrete.CacheView.chainStep execution.2
              execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
            encoding execution.1.forgery.signature.chainValue)) = some output := by
  have hparameter :=
    (capped_detailed_execution_key_components_consistent adversary execution hmem).1
  unfold detailedGameWithCache detailedGameCore at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨publicKey, secretKey⟩, keyCache⟩, _hkeygen, hrest⟩ := hmem
  unfold detailedGameAfterKeygen at hrest
  simp only at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨⟨forgery, signingLog⟩, adversaryCache⟩, _hadversary, hverifyRest⟩ := hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hverifyRest
  obtain ⟨⟨verified, finalCache⟩, hverify, hfinal⟩ := hverifyRest
  simp only [simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hfinal
  cases hfinal
  simp only at hparameter hverified ⊢
  subst verified
  have hroute :
      simulateQ romImpl
          (Concrete.scheme.verify publicKey forgery.leafIndex forgery.message forgery.signature) =
        simulateQ (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
          (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
            OracleComp HashSpec Bool) := by
    simp only [Concrete.scheme, romImpl]
    change simulateQ (unifFwdImpl HashSpec +
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp)))
      (liftM (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)) = _
    exact QueryImpl.simulateQ_add_liftM_right (unifFwdImpl HashSpec)
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))
      (Concrete.verify publicKey forgery.leafIndex forgery.message forgery.signature :
        OracleComp HashSpec Bool)
  rw [hroute] at hverify
  rw [← hparameter]
  exact Concrete.CacheReplay.verify_true_leaf_query_cached_in_largerCache publicKey
    forgery.leafIndex forgery.message forgery.signature adversaryCache finalCache finalCache
    hverify le_rfl

theorem capped_detailed_execution_verified_leaf_cached_as
    (adversary : Adversary)
    (execution : GameOutcome × QueryCache HashSpec)
    (hgame : execution ∈ support
      (detailedGameWithCache Concrete.scheme adversary))
    (encoding : Encoding) (hverified : execution.1.verified = true)
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash execution.2 execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (execution.1.forgery.message, execution.1.forgery.signature.randomness)) =
        some encoding) :
    ∃ output, execution.2
      (Concrete.CacheView.leafInput execution.1.secretKey.parameter
        execution.1.forgery.leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep execution.2
            execution.1.secretKey.parameter execution.1.forgery.leafIndex chain)
          encoding execution.1.forgery.signature.chainValue)) = some output := by
  obtain ⟨actualEncoding, output, hactualDecode, hcached⟩ :=
    capped_detailed_execution_verified_leaf_cached adversary execution hgame hverified
  have hencoding : actualEncoding = encoding := by
    rw [hdecode] at hactualDecode
    exact Option.some.inj hactualDecode.symm
  subst actualEncoding
  exact ⟨output, hcached⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/MerkleQueryPresence.lean
section

@[expose] public section

/-!
# Merkle queries cached by key generation

A lazy random-oracle run of a bottom tree caches the Merkle input of every node inside it, so key
generation caches, at every Merkle address of the bottom forest (level `ℓ`, node below
`2^(2h - ℓ - 1)`), the input made of the two replayed children
(`Concrete.keygen_cache_has_merkleInput`). That input is the only one cached at the address
(`Concrete.keygen_cache_merkleInput_eq_none_of_ne_in_largerCache`), and the replayed children are
the same in every larger cache (`Concrete.keygen_merkleChildren_eq_of_cache_le`).
-/

open OracleComp OracleSpec

namespace XmssSecurity.Concrete.CacheReplay

theorem treeNode_merkle_query_cached_in_largerCache
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (levels : Nat) (node : MerkleNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TreeSubtreeValid levels node)
    (hcontains : MerkleAddressInSubtree targetLevel targetNode levels node)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.treeNode parameter secret levels node :
          OracleComp HashSpec Digest)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, resultCache
      (Concrete.CacheView.merkleInput parameter targetLevel targetNode
        (treeNode largerCache parameter secret targetLevel.val
          (Concrete.childNode targetNode false))
        (treeNode largerCache parameter secret targetLevel.val
          (Concrete.childNode targetNode true))) = some output := by
  induction levels generalizing node initialCache resultCache digest with
  | zero => simp [MerkleAddressInSubtree] at hcontains
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleftValid := childNode_subtreeValid levels node false hvalid
      have hrightValid := childNode_subtreeValid levels node true hvalid
      rw [Concrete.treeNode_succ_eq, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨left, leftCache⟩, hleft, hrest⟩ := hmem
      have hrestAll := hrest
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
      obtain ⟨⟨right, rightCache⟩, hright, hnode⟩ := hrest
      by_cases hcurrent : targetLevel.val = levels
      · have htargetLevel : targetLevel = ⟨levels, hlevel⟩ := Fin.ext hcurrent
        subst targetLevel
        have htargetNode : targetNode = node := by
          unfold MerkleAddressInSubtree at hcontains
          have hcover : TreeCovers 0 node targetNode := by
            simpa [hcurrent] using hcontains.2
          exact (treeCovers_zero_iff node targetNode).mp hcover |>.symm
        subst targetNode
        have hrightLe : rightCache ≤ resultCache :=
          randomOracle_cache_le
            (Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            rightCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hnode)
        obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached parameter
          (.merkle ⟨levels, hlevel⟩ node) (Concrete.nodePayload left right)
          rightCache resultCache digest (by
            simpa [Concrete.nodeHash, hlevel] using hnode)
        have hleftEval := eval_answerFn_largerCache_eq_of_mem_support
          (Concrete.treeNode parameter secret levels (Concrete.childNode node false) :
            OracleComp HashSpec Digest)
          initialCache leftCache largerCache left hleft
          ((randomOracle_cache_le
            (do
              let right ← Concrete.treeNode parameter secret levels
                (Concrete.childNode node true)
              Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            leftCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hrestAll)).trans hle)
        have hrightEval := eval_answerFn_largerCache_eq_of_mem_support
          (Concrete.treeNode parameter secret levels (Concrete.childNode node true) :
            OracleComp HashSpec Digest)
          leftCache rightCache largerCache right hright (hrightLe.trans hle)
        rw [eval_treeNode] at hleftEval hrightEval
        refine ⟨output, ?_⟩
        rw [hleftEval, hrightEval]
        exact hcached
      · have htargetLt : targetLevel.val < levels := by
          unfold MerkleAddressInSubtree at hcontains
          omega
        have hleftLe : leftCache ≤ resultCache :=
          randomOracle_cache_le
            (do
              let right ← Concrete.treeNode parameter secret levels
                (Concrete.childNode node true)
              Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
              OracleComp HashSpec Digest)
            leftCache (digest, resultCache) (by
              simpa only [hlevel, ↓reduceDIte] using hrestAll)
        have hpartition := merkleAddressInSubtree_step_sum targetLevel targetNode levels
          node hlevel hvalid
        rw [ite_eq_left hcontains] at hpartition
        have hdomain : HashDomain.merkle ⟨levels, hlevel⟩ node ≠
            .merkle targetLevel targetNode := by
          intro heq
          have hlevelEq := congrArg Fin.val (HashDomain.merkle.inj heq).1
          exact hcurrent hlevelEq.symm
        rw [ite_eq_right hdomain, add_zero] at hpartition
        by_cases hleftContains : MerkleAddressInSubtree targetLevel targetNode levels
            (Concrete.childNode node false)
        · obtain ⟨output, hcached⟩ :=
            ih (Concrete.childNode node false) (Nat.le_of_succ_le hlevels)
              hleftValid hleftContains initialCache leftCache left hleft (hleftLe.trans hle)
          exact ⟨output, hleftLe hcached⟩
        · have hrightContains : MerkleAddressInSubtree targetLevel targetNode levels
              (Concrete.childNode node true) := by
            simp only [hleftContains, ite_false, zero_add] at hpartition
            split at hpartition
            · assumption
            · omega
          have hrightLe : rightCache ≤ resultCache :=
            randomOracle_cache_le
              (Concrete.nodeHash parameter ⟨levels, hlevel⟩ node left right :
                OracleComp HashSpec Digest)
              rightCache (digest, resultCache) (by
                simpa only [hlevel, ↓reduceDIte] using hnode)
          obtain ⟨output, hcached⟩ :=
            ih (Concrete.childNode node true) (Nat.le_of_succ_le hlevels)
              hrightValid hrightContains leftCache rightCache right hright (hrightLe.trans hle)
          exact ⟨output, hrightLe hcached⟩

theorem rootTree_merkle_query_cached
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (targetLevel : MerkleLevel) (targetNode : MerkleNode)
    (hnode : targetNode.val < 2 ^ (2 * treeHeight - (targetLevel.val + 1)))
    (root : Digest × (TopIndex → Option (Randomness × Encoding))) (cache largerCache : QueryCache HashSpec)
    (hmem : (root, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅))
    (hle : cache ≤ largerCache) :
    ∃ output, cache
      (Concrete.CacheView.merkleInput parameter targetLevel targetNode
        (treeNode largerCache parameter secret targetLevel.val
          (Concrete.childNode targetNode false))
        (treeNode largerCache parameter secret targetLevel.val
          (Concrete.childNode targetNode true))) = some output := by
  have hlevel := targetLevel.isLt
  have hpow : 0 < 2 ^ (treeHeight - (targetLevel.val + 1)) := pow_pos (by omega) _
  have hkey : targetNode.val / 2 ^ (treeHeight - (targetLevel.val + 1)) < topLifetime := by
    rw [Nat.div_lt_iff_lt_mul hpow, topLifetime, ← pow_add]
    convert hnode using 2
    simp only [treeHeight] at hlevel ⊢
    omega
  let key : TopIndex := ⟨_, hkey⟩
  obtain ⟨beforeCache, afterCache, digest, htree, hafter⟩ :=
    honestKeygen_runsBelow_bottomTree parameter secret topSecret _ ∅ cache root hmem key
  apply treeNode_merkle_query_cached_in_largerCache parameter secret targetLevel targetNode
    treeHeight (Concrete.bottomRootNode key) le_rfl (treeSubtreeValid_bottomRootNode key) ?_
    beforeCache afterCache largerCache digest htree (hafter.trans hle) |>.imp fun _ h => hafter h
  refine ⟨hlevel, ?_, ?_⟩
  · exact Nat.div_mul_le_self _ _
  · simp only [Concrete.bottomRootNode, key]
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hpow

end XmssSecurity.Concrete.CacheReplay

namespace XmssSecurity

theorem Concrete.keygen_cache_has_merkleInput_in_largerCache
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (2 * treeHeight - (level.val + 1))) :
    ∃ output, keyResult.2
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node
        (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node false))
        (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node true))) = some output := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey]
  exact Concrete.CacheReplay.rootTree_merkle_query_cached parameter secret topSecret topBase level node hnode
    root keyResult.2 largerCache hroot hle

theorem Concrete.keygen_cache_has_merkleInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (2 * treeHeight - (level.val + 1))) :
    ∃ output, keyResult.2
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node
        (Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node false))
        (Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node true))) = some output :=
  Concrete.keygen_cache_has_merkleInput_in_largerCache keyResult hmem keyResult.2 le_rfl
    level node hnode

theorem Concrete.keygen_cache_merkleInput_eq_none_of_ne_in_largerCache
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (2 * treeHeight - (level.val + 1)))
    (left right : Digest)
    (hne : (left, right) ≠
      (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node false),
        Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node true))) :
    keyResult.2 (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node left right) =
      none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.keygen_cache_has_merkleInput_in_largerCache keyResult hmem largerCache hle
      level node hnode
  cases hforged : keyResult.2
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node left right) with
  | none => rfl
  | some forgedOutput =>
      exfalso
      apply hne
      apply Concrete.nodePayload_injective
      exact payload_eq_of_tweakableHashInput_eq keyResult.1.2.parameter
        (.merkle level node)
        (Concrete.keygen_cache_unique_merkleAddress keyResult hmem level node
          (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node left right)
          (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node
            (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
              keyResult.1.2.chainStart level.val (Concrete.childNode node false))
            (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
              keyResult.1.2.chainStart level.val (Concrete.childNode node true)))
          forgedOutput honestOutput (by simp [Concrete.CacheView.merkleInput])
          (by simp [Concrete.CacheView.merkleInput]) hforged hhonest)

theorem Concrete.keygen_merkleChildren_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (level : MerkleLevel) (node : MerkleNode)
    (hnode : node.val < 2 ^ (2 * treeHeight - (level.val + 1))) :
    (Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node false),
      Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node true)) =
    (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node false),
      Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
        keyResult.1.2.chainStart level.val (Concrete.childNode node true)) := by
  obtain ⟨initialOutput, hinitial⟩ :=
    Concrete.keygen_cache_has_merkleInput keyResult hmem level node hnode
  obtain ⟨largerOutput, hlarger⟩ :=
    Concrete.keygen_cache_has_merkleInput_in_largerCache keyResult hmem largerCache hle
      level node hnode
  apply Concrete.nodePayload_injective
  exact payload_eq_of_tweakableHashInput_eq keyResult.1.2.parameter (.merkle level node)
    (Concrete.keygen_cache_unique_merkleAddress keyResult hmem level node
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node
        (Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node false))
        (Concrete.CacheReplay.treeNode keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node true)))
      (Concrete.CacheView.merkleInput keyResult.1.2.parameter level node
        (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node false))
        (Concrete.CacheReplay.treeNode largerCache keyResult.1.2.parameter
          keyResult.1.2.chainStart level.val (Concrete.childNode node true)))
      initialOutput largerOutput (by simp [Concrete.CacheView.merkleInput])
      (by simp [Concrete.CacheView.merkleInput]) hinitial hlarger)

end XmssSecurity
end

end

-- XmssSecurity/Proof/MerkleVerificationQueryPresence.lean
section

@[expose] public section

/-!
# The bottom tree's queries in a successful verification

A successful verification splits into runs after its message digest, its recovered endpoints and its
leaf (`VerifiedDigestRun`, `VerifiedEndpointsRun`, `VerifiedLeafRun`), and then its authentication
path's run up to the bottom root (`VerifiedAuthenticationRootRun`). That path caches, at every
level, the Merkle input of the node the forged path ascends to from the recovered leaf, as a larger
cache replays it (`verify_true_merkle_query_cached_as_in_largerCache`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Concrete.CacheReplay

def verificationAfterEncoding (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (encoding : Encoding) : OracleComp HashSpec Bool := do
  let endpoints ← Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature
  let leaf ← Concrete.leafHash publicKey.parameter leafIndex endpoints
  Concrete.verifyAfterLeaf publicKey leafIndex signature leaf

attribute [irreducible] verificationAfterEncoding

def verificationAfterEndpoints (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (endpoints : ChainIndex → Digest) : OracleComp HashSpec Bool := do
  let leaf ← Concrete.leafHash publicKey.parameter leafIndex endpoints
  Concrete.verifyAfterLeaf publicKey leafIndex signature leaf

attribute [irreducible] verificationAfterEndpoints

def authenticationRootComputation (parameter : PublicParameter) (leafIndex : LeafIndex)
    (signature : Signature) (levels : Nat) (leaf : Digest) : OracleComp HashSpec Digest :=
  Concrete.authenticationRoot parameter leafIndex signature levels leaf

def verificationAfterLeafRoot (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (leaf : Digest) : OracleComp HashSpec Bool := do
  let root ← authenticationRootComputation publicKey.parameter leafIndex signature treeHeight leaf
  Concrete.verifyTop publicKey (topKeyOf leafIndex) root signature.top

theorem verificationAfterLeafRoot_eq (publicKey : PublicKey) (leafIndex : LeafIndex)
    (signature : Signature) (leaf : Digest) :
    verificationAfterLeafRoot publicKey leafIndex signature leaf =
      (Concrete.verifyAfterLeaf publicKey leafIndex signature leaf : OracleComp HashSpec Bool) := by
  unfold verificationAfterLeafRoot authenticationRootComputation Concrete.verifyAfterLeaf
  rfl

attribute [irreducible] authenticationRootComputation verificationAfterLeafRoot

inductive VerifiedDigestRun
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (initialCache resultCache : QueryCache HashSpec) : Prop where
  | intro (actualEncoding : Encoding) (digestCache : QueryCache HashSpec) (digest : Digest)
      (digest_mem : (digest, digestCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.encodingHash publicKey.parameter leafIndex message signature.randomness :
            OracleComp HashSpec Digest)).run initialCache))
      (decode_eq : TargetSum.decodeDigest digest = some actualEncoding)
      (rest_mem : (true, resultCache) ∈ support
        ((simulateQ randomOracle
          (verificationAfterEncoding publicKey leafIndex signature actualEncoding)).run digestCache))
      (digest_le : digestCache ≤ resultCache) :
      VerifiedDigestRun publicKey leafIndex message signature initialCache resultCache

theorem verify_true_digestRun
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (initialCache resultCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)).run initialCache)) :
    VerifiedDigestRun publicKey leafIndex message signature initialCache resultCache := by
  unfold Concrete.verify at hmem
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨digest, digestCache⟩, hdigest, hafterDigest⟩ := hmem
  cases hdecode : TargetSum.decodeDigest digest with
  | none =>
      simp only [hdecode, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq, Bool.true_eq_false] at hafterDigest
      exact hafterDigest.1.elim
  | some encoding =>
      have hrest : (true, resultCache) ∈ support
          ((simulateQ randomOracle
            (verificationAfterEncoding publicKey leafIndex signature encoding)).run digestCache) := by
        simpa only [hdecode, verificationAfterEncoding] using hafterDigest
      exact .intro encoding digestCache digest hdigest hdecode hrest
        (randomOracle_cache_le
          (verificationAfterEncoding publicKey leafIndex signature encoding)
          digestCache (true, resultCache) hrest)

inductive VerifiedEndpointsRun
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (initialCache resultCache : QueryCache HashSpec) : Prop where
  | intro (actualEncoding : Encoding) (digestCache endpointsCache : QueryCache HashSpec)
      (digest : Digest) (endpoints : ChainIndex → Digest)
      (digest_mem : (digest, digestCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.encodingHash publicKey.parameter leafIndex message signature.randomness :
            OracleComp HashSpec Digest)).run initialCache))
      (decode_eq : TargetSum.decodeDigest digest = some actualEncoding)
      (endpoints_mem : (endpoints, endpointsCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.recoverEndpoints publicKey.parameter leafIndex actualEncoding signature :
            OracleComp HashSpec (ChainIndex → Digest))).run digestCache))
      (rest_mem : (true, resultCache) ∈ support
        ((simulateQ randomOracle
          (verificationAfterEndpoints publicKey leafIndex signature endpoints)).run endpointsCache))
      (digest_le : digestCache ≤ resultCache) (endpoints_le : endpointsCache ≤ resultCache) :
      VerifiedEndpointsRun publicKey leafIndex message signature initialCache resultCache

theorem VerifiedDigestRun.toEndpointsRun
    {publicKey : PublicKey} {leafIndex : LeafIndex} {message : Message} {signature : Signature}
    {initialCache resultCache : QueryCache HashSpec}
    (run : VerifiedDigestRun publicKey leafIndex message signature initialCache resultCache) :
    VerifiedEndpointsRun publicKey leafIndex message signature initialCache resultCache := by
  obtain ⟨actualEncoding, digestCache, digest, hdigest, hdecode, hrest, hdigestLe⟩ := run
  unfold verificationAfterEncoding at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨endpoints, endpointsCache⟩, hendpoints, hafterEndpoints⟩ := hrest
  have hafter : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (verificationAfterEndpoints publicKey leafIndex signature endpoints)).run endpointsCache) := by
    simpa only [verificationAfterEndpoints] using hafterEndpoints
  exact .intro actualEncoding digestCache endpointsCache digest endpoints hdigest hdecode
    hendpoints hafter hdigestLe
    (randomOracle_cache_le (verificationAfterEndpoints publicKey leafIndex signature endpoints)
      endpointsCache (true, resultCache) hafter)

inductive VerifiedLeafRun
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (initialCache resultCache : QueryCache HashSpec) : Prop where
  | intro (actualEncoding : Encoding)
      (digestCache endpointsCache leafCache : QueryCache HashSpec)
      (digest : Digest) (endpoints : ChainIndex → Digest) (leaf : Digest)
      (digest_mem : (digest, digestCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.encodingHash publicKey.parameter leafIndex message signature.randomness :
            OracleComp HashSpec Digest)).run initialCache))
      (decode_eq : TargetSum.decodeDigest digest = some actualEncoding)
      (endpoints_mem : (endpoints, endpointsCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.recoverEndpoints publicKey.parameter leafIndex actualEncoding signature :
            OracleComp HashSpec (ChainIndex → Digest))).run digestCache))
      (leaf_mem : (leaf, leafCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.leafHash publicKey.parameter leafIndex endpoints :
            OracleComp HashSpec Digest)).run endpointsCache))
      (rest_mem : (true, resultCache) ∈ support
        ((simulateQ randomOracle
          (Concrete.verifyAfterLeaf publicKey leafIndex signature leaf :
            OracleComp HashSpec Bool)).run leafCache))
      (digest_le : digestCache ≤ resultCache) (endpoints_le : endpointsCache ≤ resultCache)
      (leaf_le : leafCache ≤ resultCache) :
      VerifiedLeafRun publicKey leafIndex message signature initialCache resultCache

theorem VerifiedEndpointsRun.toLeafRun
    {publicKey : PublicKey} {leafIndex : LeafIndex} {message : Message} {signature : Signature}
    {initialCache resultCache : QueryCache HashSpec}
    (run : VerifiedEndpointsRun publicKey leafIndex message signature initialCache resultCache) :
    VerifiedLeafRun publicKey leafIndex message signature initialCache resultCache := by
  obtain ⟨actualEncoding, digestCache, endpointsCache, digest, endpoints, hdigest, hdecode,
      hendpoints, hrest, hdigestLe, hendpointsLe⟩ := run
  unfold verificationAfterEndpoints at hrest
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
  obtain ⟨⟨leaf, leafCache⟩, hleaf, hafterLeaf⟩ := hrest
  exact .intro actualEncoding digestCache endpointsCache leafCache digest endpoints leaf hdigest
    hdecode hendpoints hleaf hafterLeaf hdigestLe hendpointsLe
    (randomOracle_cache_le
      (Concrete.verifyAfterLeaf publicKey leafIndex signature leaf : OracleComp HashSpec Bool)
      leafCache (true, resultCache) hafterLeaf)

theorem authenticationRootRun_of_verifyAfterLeaf
    (publicKey : PublicKey) (leafIndex : LeafIndex) (signature : Signature)
    (leafCache : QueryCache HashSpec) (leaf : Digest) (resultCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verifyAfterLeaf publicKey leafIndex signature leaf :
          OracleComp HashSpec Bool)).run leafCache)) :
    ∃ rootCache root,
      (root, rootCache) ∈ support
        ((simulateQ randomOracle
          (authenticationRootComputation publicKey.parameter leafIndex signature treeHeight leaf)).run
            leafCache) ∧
      rootCache ≤ resultCache := by
  have hmem' : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (verificationAfterLeafRoot publicKey leafIndex signature leaf)).run leafCache) := by
    rw [verificationAfterLeafRoot_eq]
    exact hmem
  unfold verificationAfterLeafRoot at hmem'
  rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hmem'
  obtain ⟨⟨root, rootCache⟩, hroot, hresult⟩ := hmem'
  exact ⟨rootCache, root, hroot,
    randomOracle_cache_le (Concrete.verifyTop publicKey (topKeyOf leafIndex) root signature.top :
      OracleComp HashSpec Bool) rootCache (true, resultCache) hresult⟩

inductive VerifiedAuthenticationRootRun
    (publicKey : PublicKey) (leafIndex : LeafIndex) (signature : Signature)
    (encoding : Encoding) (resultCache largerCache : QueryCache HashSpec) : Prop where
  | intro (leafCache : QueryCache HashSpec) (leaf : Digest)
      (rootCache : QueryCache HashSpec) (root : Digest)
      (root_mem : (root, rootCache) ∈ support
        ((simulateQ randomOracle
          (authenticationRootComputation publicKey.parameter leafIndex signature treeHeight leaf)).run
            leafCache))
      (root_le : rootCache ≤ resultCache)
      (leaf_eq : Concrete.CacheView.leafHash largerCache publicKey.parameter leafIndex
        (recoveredEndpoints
          (fun chain => Concrete.CacheView.chainStep largerCache publicKey.parameter leafIndex chain)
          encoding signature.chainValue) = leaf) :
      VerifiedAuthenticationRootRun publicKey leafIndex signature encoding resultCache largerCache

theorem verify_true_authenticationRoot_support_in_largerCache
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (encoding : Encoding)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)).run initialCache))
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache publicKey.parameter leafIndex
        (message, signature.randomness)) = some encoding)
    (hle : resultCache ≤ largerCache) :
    VerifiedAuthenticationRootRun publicKey leafIndex signature encoding resultCache largerCache := by
  have leafRun :=
    ((verify_true_digestRun publicKey leafIndex message signature initialCache resultCache hmem).toEndpointsRun).toLeafRun
  obtain ⟨actualEncoding, digestCache, endpointsCache, leafCache, digest, endpoints, leaf,
      hdigest, hactualDecode, hendpoints, hleaf, hafterLeaf, hdigestLe,
      hendpointsLe, hleafLe⟩ := leafRun
  obtain ⟨rootCache, root, hroot, hrootLe⟩ :=
    authenticationRootRun_of_verifyAfterLeaf publicKey leafIndex signature leafCache leaf
      resultCache hafterLeaf
  have hdigestEval := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.encodingHash publicKey.parameter leafIndex message signature.randomness :
      OracleComp HashSpec Digest)
    initialCache digestCache largerCache digest hdigest (hdigestLe.trans hle)
  rw [eval_encodingHash] at hdigestEval
  have hencoding : actualEncoding = encoding := by
    rw [hdigestEval, hactualDecode] at hdecode
    exact Option.some.inj hdecode
  subst actualEncoding
  have hendpointsEval := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.recoverEndpoints publicKey.parameter leafIndex encoding signature :
      OracleComp HashSpec (ChainIndex → Digest))
    digestCache endpointsCache largerCache endpoints hendpoints (hendpointsLe.trans hle)
  rw [eval_recoverEndpoints] at hendpointsEval
  have hleafEval := eval_answerFn_largerCache_eq_of_mem_support
    (Concrete.leafHash publicKey.parameter leafIndex endpoints : OracleComp HashSpec Digest)
    endpointsCache leafCache largerCache leaf hleaf (hleafLe.trans hle)
  rw [eval_leafHash] at hleafEval
  refine .intro leafCache leaf rootCache root hroot hrootLe ?_
  exact (congrArg
    (Concrete.CacheView.leafHash largerCache publicKey.parameter leafIndex)
    hendpointsEval).trans hleafEval

theorem authenticationRoot_query_cached_as_in_largerCache
    (parameter : PublicParameter) (leafIndex : LeafIndex) (signature : Signature)
    (levels : Nat) (leaf : Digest) (target : MerkleLevel)
    (htarget : target.val < levels) (hlevels : levels ≤ treeHeight)
    (initialCache resultCache largerCache : QueryCache HashSpec) (root : Digest)
    (hmem : (root, resultCache) ∈ support
      ((simulateQ randomOracle
        (authenticationRootComputation parameter leafIndex signature levels leaf)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, resultCache
      (Concrete.CacheView.nodeInput parameter leafIndex target
        (Merkle.ascend (Concrete.CacheView.nodeHash largerCache parameter leafIndex)
          (Concrete.signaturePath signature) 0 target.val leaf)
        (Concrete.signaturePath signature target.val)) = some output := by
  unfold authenticationRootComputation at hmem
  induction levels generalizing initialCache resultCache root with
  | zero => omega
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      rw [Concrete.authenticationRoot, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨current, currentCache⟩, hcurrent, hnode⟩ := hmem
      have hcurrentLe : currentCache ≤ resultCache :=
        randomOracle_cache_le
          (Concrete.authenticationNodeHash parameter leafIndex levels current
            (Concrete.signaturePath signature levels) : OracleComp HashSpec Digest)
          currentCache (root, resultCache) hnode
      by_cases heq : target.val = levels
      · have htargetEq : target = ⟨levels, hlevel⟩ := Fin.ext heq
        subst target
        have hcurrentEval := eval_answerFn_largerCache_eq_of_mem_support
          (Concrete.authenticationRoot parameter leafIndex signature levels leaf :
            OracleComp HashSpec Digest)
          initialCache currentCache largerCache current hcurrent (hcurrentLe.trans hle)
        rw [eval_authenticationRoot] at hcurrentEval
        unfold Concrete.authenticationNodeHash at hnode
        simp only [hlevel, ↓reduceDIte] at hnode
        by_cases hbit : leafIndex.val.testBit levels = true
        · simp only [hbit, ↓reduceIte] at hnode
          obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached parameter
            (.merkle ⟨levels, hlevel⟩ (Concrete.CacheView.nodeIndex leafIndex levels))
            (Concrete.nodePayload (Concrete.signaturePath signature levels) current)
            currentCache resultCache root (by
              simpa [Concrete.nodeHash] using hnode)
          refine ⟨output, ?_⟩
          rw [hcurrentEval]
          change resultCache
            (XmssSecurity.tweakableHashInput parameter
              (.merkle ⟨levels, hlevel⟩ (Concrete.CacheView.nodeIndex leafIndex levels))
              (if leafIndex.val.testBit levels = true then
                Concrete.nodePayload (Concrete.signaturePath signature levels) current
              else Concrete.nodePayload current
                (Concrete.signaturePath signature levels))) = some output
          rw [ite_eq_left hbit]
          exact hcached
        · have hbitFalse : leafIndex.val.testBit levels = false :=
            Bool.eq_false_of_not_eq_true hbit
          simp only [hbitFalse, Bool.false_eq_true, ↓reduceIte] at hnode
          obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached parameter
            (.merkle ⟨levels, hlevel⟩ (Concrete.CacheView.nodeIndex leafIndex levels))
            (Concrete.nodePayload current (Concrete.signaturePath signature levels))
            currentCache resultCache root (by
              simpa [Concrete.nodeHash] using hnode)
          refine ⟨output, ?_⟩
          rw [hcurrentEval]
          change resultCache
            (XmssSecurity.tweakableHashInput parameter
              (.merkle ⟨levels, hlevel⟩ (Concrete.CacheView.nodeIndex leafIndex levels))
              (if leafIndex.val.testBit levels = true then
                Concrete.nodePayload (Concrete.signaturePath signature levels) current
              else Concrete.nodePayload current
                (Concrete.signaturePath signature levels))) = some output
          rw [ite_eq_right hbit]
          exact hcached
      · have htargetLt : target.val < levels := by omega
        obtain ⟨output, hcached⟩ := ih htargetLt (Nat.le_of_succ_le hlevels)
          initialCache currentCache current hcurrent (hcurrentLe.trans hle)
        exact ⟨output, hcurrentLe hcached⟩

theorem verify_true_merkle_query_cached_as_in_largerCache
    (publicKey : PublicKey) (leafIndex : LeafIndex) (message : Message) (signature : Signature)
    (encoding : Encoding) (target : MerkleLevel)
    (initialCache resultCache largerCache : QueryCache HashSpec)
    (hmem : (true, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.verify publicKey leafIndex message signature :
          OracleComp HashSpec Bool)).run initialCache))
    (hdecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash largerCache publicKey.parameter leafIndex
        (message, signature.randomness)) = some encoding)
    (hle : resultCache ≤ largerCache) :
    ∃ output, resultCache
      (Concrete.CacheView.nodeInput publicKey.parameter leafIndex target
        (Merkle.ascend (Concrete.CacheView.nodeHash largerCache publicKey.parameter leafIndex)
          (Concrete.signaturePath signature) 0 target.val
          (Concrete.CacheView.leafHash largerCache publicKey.parameter leafIndex
            (recoveredEndpoints
              (fun chain => Concrete.CacheView.chainStep largerCache publicKey.parameter
                leafIndex chain)
              encoding signature.chainValue)))
        (Concrete.signaturePath signature target.val)) = some output := by
  obtain ⟨leafCache, leaf, rootCache, root, hroot, hrootLe, hleaf⟩ :=
    verify_true_authenticationRoot_support_in_largerCache publicKey leafIndex message signature
      encoding initialCache resultCache largerCache hmem hdecode hle
  obtain ⟨output, hcached⟩ := authenticationRoot_query_cached_as_in_largerCache
    publicKey.parameter leafIndex signature treeHeight leaf target target.isLt le_rfl leafCache
    rootCache largerCache root hroot (hrootLe.trans hle)
  rw [hleaf]
  exact ⟨output, hrootLe hcached⟩

end XmssSecurity.Concrete.CacheReplay
end

end

-- XmssSecurity/Proof/TopKeygenQueryBound.lean
section

@[expose] public section

/-!
# Key generation queries each top chain, leaf and Merkle address at most once

Only the top tree queries those addresses: the bottom trees query bottom domains, and the top grinding
only top message digests. The top tree queries each such address at most once.
-/

open OracleComp OracleSpec

namespace XmssSecurity

-- The top tree is fully concrete at `treeHeight`; keep elaboration from unfolding it.
attribute [local irreducible] Concrete.topTreeNode

def TopCovers (levels : Nat) (node : TopNode) (key : TopIndex) : Prop :=
  node.val * 2 ^ levels ≤ key.val ∧ key.val < (node.val + 1) * 2 ^ levels

instance (levels : Nat) (node : TopNode) (key : TopIndex) :
    Decidable (TopCovers levels node key) := by
  unfold TopCovers
  infer_instance

def TopSubtreeValid (levels : Nat) (node : TopNode) : Prop :=
  (node.val + 1) * 2 ^ levels ≤ topLifetime

theorem topChildNode_subtreeValid (levels : Nat) (node : TopNode)
    (right : Bool) (hvalid : TopSubtreeValid (levels + 1) node) :
    TopSubtreeValid levels (Concrete.topChildNode node right) := by
  unfold TopSubtreeValid
  rw [Concrete.CacheReplay.topChildNode_val levels node right hvalid]
  unfold TopSubtreeValid at hvalid
  rw [pow_succ] at hvalid
  have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
  split <;> nlinarith

theorem topCovers_children_sum (levels : Nat) (node : TopNode) (key : TopIndex)
    (hvalid : TopSubtreeValid (levels + 1) node) :
    (if TopCovers levels (Concrete.topChildNode node false) key then 1 else 0) +
        (if TopCovers levels (Concrete.topChildNode node true) key then 1 else 0) =
      if TopCovers (levels + 1) node key then 1 else 0 := by
  by_cases hleft : TopCovers levels (Concrete.topChildNode node false) key
  <;> by_cases hright : TopCovers levels (Concrete.topChildNode node true) key
  <;> by_cases hparent : TopCovers (levels + 1) node key
  <;> simp only [hleft, hright, hparent, ↓reduceIte]
  all_goals
    unfold TopCovers at hleft hright hparent
    simp only [Concrete.CacheReplay.topChildNode_val levels node false hvalid,
      Concrete.CacheReplay.topChildNode_val levels node true hvalid,
      Bool.false_eq_true, ↓reduceIte] at hleft hright
    rw [pow_succ] at hparent
    have hpow : 0 < 2 ^ levels := pow_pos (by omega) _
    ring_nf at hleft hright hparent
    omega

theorem topCovers_zero_iff (node : TopNode) (key : TopIndex) :
    TopCovers 0 node key ↔ node = key := by
  constructor
  · intro h
    apply Fin.ext
    unfold TopCovers at h
    simp only [pow_zero, mul_one] at h
    omega
  · rintro rfl
    unfold TopCovers
    simp

theorem topSubtreeValid_mono {small large : Nat} {node : TopNode}
    (hle : small ≤ large) (hvalid : TopSubtreeValid large node) :
    TopSubtreeValid small node := by
  unfold TopSubtreeValid at hvalid ⊢
  have hpow : 2 ^ small ≤ 2 ^ large := Nat.pow_le_pow_right (by omega) hle
  nlinarith

/-! ### Top chains and leaves -/

theorem Concrete.topChainWalk_queryBound_zero_of_avoids
    (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) (targetDomain : HashDomain)
    (havoid : ∀ offset, offset < steps →
      ∀ hvalid : position + offset < chainLength - 1,
        HashDomain.topChain key chain ⟨position + offset, hvalid⟩ ≠ targetDomain) :
    (Concrete.topChainWalk parameter key chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter targetDomain) 0 := by
  induction steps with
  | zero => simp [Concrete.topChainWalk]
  | succ steps ih =>
      rw [Concrete.topChainWalk]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (ih fun offset hoffset => havoid offset (by omega)) ?_
      intro previous _
      split
      · exact Concrete.tweakableHash_queryBound_atOtherAddress parameter targetDomain
          (.topChain key chain ⟨position + steps, by assumption⟩)
          (Concrete.digestBytes previous) (havoid steps (by omega) _)
      · simp

theorem Concrete.topChainWalk_queryBound_atAddress
    (parameter : PublicParameter) (key : TopIndex) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) (targetDomain : HashDomain) :
    (Concrete.topChainWalk parameter key chain position steps value :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter targetDomain) 1 := by
  induction steps with
  | zero => simp [Concrete.topChainWalk]
  | succ steps ih =>
      rw [Concrete.topChainWalk]
      split
      · rename_i hposition
        let calledDomain : HashDomain :=
          .topChain key chain ⟨position + steps, hposition⟩
        by_cases heq : calledDomain = targetDomain
        · subst targetDomain
          have hprefix :
              (Concrete.topChainWalk parameter key chain position steps value :
                OracleComp HashSpec Digest).IsQueryBoundP
                  (AtHashAddress parameter calledDomain) 0 := by
            apply Concrete.topChainWalk_queryBound_zero_of_avoids
            intro offset hoffset hvalid hsame
            simp only [calledDomain, HashDomain.topChain.injEq, Fin.mk.injEq] at hsame
            omega
          refine OracleComp.isQueryBoundP_bind (m := 1) hprefix ?_
          intro previous _
          exact Concrete.tweakableHash_queryBound_atAddress parameter calledDomain
            (Concrete.digestBytes previous)
        · refine OracleComp.isQueryBoundP_bind (m := 0) ih ?_
          intro previous _
          exact Concrete.tweakableHash_queryBound_atOtherAddress parameter targetDomain
            calledDomain (Concrete.digestBytes previous) heq
      · refine OracleComp.isQueryBoundP_bind (m := 0) ih ?_
        intro previous _
        simp

/-- A top leaf queries the top chain addresses of its own key only, each at most once. -/
theorem Concrete.topLeafAt_queryBound_chainAddress
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (key targetKey : TopIndex) (targetChain : ChainIndex) (targetStep : ChainStep) :
    (Concrete.topLeafAt parameter topSecret key : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.topChain targetKey targetChain targetStep))
      (if key = targetKey then 1 else 0) := by
  have hleaf (endpoints : ChainIndex → Digest) :
      (Concrete.topLeafHash parameter key endpoints : OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.topChain targetKey targetChain targetStep)) 0 :=
    Concrete.tweakableHash_queryBound_atOtherAddress parameter
      (.topChain targetKey targetChain targetStep) (.topLeaf key)
      (Concrete.leafPayload endpoints) (by simp)
  rw [Concrete.topLeafAt]
  by_cases hkey : key = targetKey
  · subst targetKey
    rw [ite_eq_left rfl]
    refine OracleComp.isQueryBoundP_bind (m := 0) ?_ fun endpoints _ => hleaf endpoints
    rw [Concrete.topOneTimePublicKey]
    apply Concrete.sequenceFin_queryBound_one _ _ targetChain
    · exact Concrete.topChainWalk_queryBound_atAddress parameter key targetChain 0
        (chainLength - 1) (topSecret key targetChain) _
    · intro chain hchain
      apply Concrete.topChainWalk_queryBound_zero_of_avoids
      intro offset _ hvalid heq
      simp only [HashDomain.topChain.injEq] at heq
      exact hchain heq.2.1
  · rw [ite_eq_right hkey]
    refine OracleComp.isQueryBoundP_bind (m := 0) ?_ fun endpoints _ => hleaf endpoints
    rw [Concrete.topOneTimePublicKey]
    refine Concrete.sequenceFin_queryBound_zero _ _ fun chain => ?_
    apply Concrete.topChainWalk_queryBound_zero_of_avoids
    intro offset _ hvalid heq
    simp only [HashDomain.topChain.injEq] at heq
    exact hkey heq.1

/-- A top leaf queries its own leaf address once and no other top leaf address. -/
theorem Concrete.topLeafAt_queryBound_leafAddress
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (key targetKey : TopIndex) :
    (Concrete.topLeafAt parameter topSecret key : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.topLeaf targetKey)) (if key = targetKey then 1 else 0) := by
  have hchains : (Concrete.topOneTimePublicKey parameter topSecret key :
      OracleComp HashSpec (ChainIndex → Digest)).IsQueryBoundP
        (AtHashAddress parameter (.topLeaf targetKey)) 0 := by
    rw [Concrete.topOneTimePublicKey]
    refine Concrete.sequenceFin_queryBound_zero _ _ fun chain => ?_
    apply Concrete.topChainWalk_queryBound_zero_of_avoids
    intro offset _ hvalid heq
    cases heq
  rw [Concrete.topLeafAt]
  by_cases hkey : key = targetKey
  · subst targetKey
    rw [ite_eq_left rfl]
    exact OracleComp.isQueryBoundP_bind (n := 0) (m := 1) hchains fun endpoints _ =>
      Concrete.tweakableHash_queryBound_atAddress parameter (.topLeaf key)
        (Concrete.leafPayload endpoints)
  · rw [ite_eq_right hkey]
    exact OracleComp.isQueryBoundP_bind (n := 0) (m := 0) hchains fun endpoints _ =>
      Concrete.tweakableHash_queryBound_atOtherAddress parameter (.topLeaf targetKey)
        (.topLeaf key) (Concrete.leafPayload endpoints) (by simpa using hkey)

theorem Concrete.topLeafAt_queryBound_zero_merkleAddress
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (key : TopIndex) (targetLevel : MerkleLevel) (targetNode : TopNode) :
    (Concrete.topLeafAt parameter topSecret key : OracleComp HashSpec Digest).IsQueryBoundP
      (AtHashAddress parameter (.topMerkle targetLevel targetNode)) 0 := by
  rw [Concrete.topLeafAt]
  refine OracleComp.isQueryBoundP_bind (m := 0) ?_ ?_
  · rw [Concrete.topOneTimePublicKey]
    refine Concrete.sequenceFin_queryBound_zero _ _ fun chain => ?_
    apply Concrete.topChainWalk_queryBound_zero_of_avoids
    intro offset _ hvalid heq
    cases heq
  · intro endpoints _
    exact Concrete.tweakableHash_queryBound_atOtherAddress parameter _ (.topLeaf key)
      (Concrete.leafPayload endpoints) (by simp)

/-! ### The top tree -/

/-- The top tree queries a top chain or leaf address of the keys it covers, at most once. -/
theorem Concrete.topTreeNode_queryBound_keyAddress
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (targetKey : TopIndex) (target : HashDomain)
    (hleaf : ∀ key, (Concrete.topLeafAt parameter topSecret key :
      OracleComp HashSpec Digest).IsQueryBoundP (AtHashAddress parameter target)
        (if key = targetKey then 1 else 0))
    (hmerkle : ∀ level node, HashDomain.topMerkle level node ≠ target)
    (levels : Nat) (node : TopNode) (hlevels : levels ≤ treeHeight)
    (hvalid : TopSubtreeValid levels node) :
    (Concrete.topTreeNode parameter topSecret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP (AtHashAddress parameter target)
        (if TopCovers levels node targetKey then 1 else 0) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.topTreeNode]
      simpa only [topCovers_zero_iff] using hleaf node
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleft := ih (Concrete.topChildNode node false) (Nat.le_of_succ_le hlevels)
        (topChildNode_subtreeValid levels node false hvalid)
      have hright := ih (Concrete.topChildNode node true) (Nat.le_of_succ_le hlevels)
        (topChildNode_subtreeValid levels node true hvalid)
      rw [Concrete.topTreeNode, ← topCovers_children_sum levels node targetKey hvalid]
      refine OracleComp.isQueryBoundP_bind hleft fun left _ => ?_
      refine (OracleComp.isQueryBoundP_bind (m := 0) hright fun right _ => ?_).mono (by omega)
      simp only [hlevel, ↓reduceDIte]
      exact Concrete.tweakableHash_queryBound_atOtherAddress parameter target
        (.topMerkle ⟨levels, hlevel⟩ node) (Concrete.nodePayload left right) (hmerkle _ _)

def TopMerkleInSubtree (targetLevel : MerkleLevel) (targetNode : TopNode)
    (levels : Nat) (node : TopNode) : Prop :=
  targetLevel.val < levels ∧ TopCovers (levels - (targetLevel.val + 1)) node targetNode

instance (targetLevel : MerkleLevel) (targetNode : TopNode) (levels : Nat) (node : TopNode) :
    Decidable (TopMerkleInSubtree targetLevel targetNode levels node) := by
  unfold TopMerkleInSubtree
  infer_instance

theorem topMerkleInSubtree_step_sum
    (targetLevel : MerkleLevel) (targetNode : TopNode)
    (levels : Nat) (node : TopNode) (hlevel : levels < treeHeight)
    (hvalid : TopSubtreeValid (levels + 1) node) :
    (if TopMerkleInSubtree targetLevel targetNode levels
          (Concrete.topChildNode node false) then 1 else 0) +
        ((if TopMerkleInSubtree targetLevel targetNode levels
          (Concrete.topChildNode node true) then 1 else 0) +
          if HashDomain.topMerkle ⟨levels, hlevel⟩ node =
            .topMerkle targetLevel targetNode then 1 else 0) =
      if TopMerkleInSubtree targetLevel targetNode (levels + 1) node then 1 else 0 := by
  by_cases hlt : targetLevel.val < levels
  · have hparentLt : targetLevel.val < levels + 1 := by omega
    have hexponent : levels + 1 - (targetLevel.val + 1) =
        (levels - (targetLevel.val + 1)) + 1 := by omega
    have hsmall : (levels - (targetLevel.val + 1)) + 1 ≤ levels + 1 := by omega
    have hpartition := topCovers_children_sum
      (levels - (targetLevel.val + 1)) node targetNode
      (topSubtreeValid_mono hsmall hvalid)
    have hdomain : HashDomain.topMerkle ⟨levels, hlevel⟩ node ≠
        .topMerkle targetLevel targetNode := by
      intro heq
      have hlevelEq := congrArg Fin.val (HashDomain.topMerkle.inj heq).1
      simp only at hlevelEq
      omega
    unfold TopMerkleInSubtree
    simp only [hlt, hparentLt, true_and, hdomain, ite_false, add_zero]
    rw [hexponent]
    exact hpartition
  · by_cases heq : targetLevel.val = levels
    · have hlevelEq : targetLevel = ⟨levels, hlevel⟩ := by
        apply Fin.ext
        exact heq
      subst targetLevel
      simp only [TopMerkleInSubtree, lt_self_iff_false, false_and, ite_false,
        Nat.lt_succ_self, true_and, Nat.sub_self, topCovers_zero_iff,
        HashDomain.topMerkle.injEq]
      simp
    · have habove : levels < targetLevel.val := by omega
      have hnotParent : ¬targetLevel.val < levels + 1 := by omega
      have hdomain : HashDomain.topMerkle ⟨levels, hlevel⟩ node ≠
          .topMerkle targetLevel targetNode := by
        intro hsame
        have hlevelEq := congrArg Fin.val (HashDomain.topMerkle.inj hsame).1
        simp only at hlevelEq
        omega
      simp [TopMerkleInSubtree, hlt, hnotParent, hdomain]

theorem Concrete.topTreeNode_queryBound_merkleAddress
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (targetLevel : MerkleLevel) (targetNode : TopNode)
    (levels : Nat) (node : TopNode)
    (hlevels : levels ≤ treeHeight) (hvalid : TopSubtreeValid levels node) :
    (Concrete.topTreeNode parameter topSecret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP
        (AtHashAddress parameter (.topMerkle targetLevel targetNode))
        (if TopMerkleInSubtree targetLevel targetNode levels node then 1 else 0) := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.topTreeNode]
      simpa [TopMerkleInSubtree] using
        Concrete.topLeafAt_queryBound_zero_merkleAddress parameter topSecret node
          targetLevel targetNode
  | succ levels ih =>
      have hlevel : levels < treeHeight := Nat.lt_of_succ_le hlevels
      have hleft := ih (Concrete.topChildNode node false) (Nat.le_of_succ_le hlevels)
        (topChildNode_subtreeValid levels node false hvalid)
      have hright := ih (Concrete.topChildNode node true) (Nat.le_of_succ_le hlevels)
        (topChildNode_subtreeValid levels node true hvalid)
      rw [Concrete.topTreeNode,
        ← topMerkleInSubtree_step_sum targetLevel targetNode levels node hlevel hvalid]
      refine OracleComp.isQueryBoundP_bind hleft fun left _ => ?_
      refine OracleComp.isQueryBoundP_bind hright fun right _ => ?_
      simp only [hlevel, ↓reduceDIte]
      by_cases heq : HashDomain.topMerkle ⟨levels, hlevel⟩ node =
          .topMerkle targetLevel targetNode
      · simp only [heq, ite_eq_left]
        obtain ⟨hlevelEq, hnodeEq⟩ := HashDomain.topMerkle.inj heq
        subst targetLevel
        subst targetNode
        exact Concrete.tweakableHash_queryBound_atAddress parameter
          (.topMerkle ⟨levels, hlevel⟩ node) (Concrete.nodePayload left right)
      · simp only [heq, ite_false]
        exact Concrete.tweakableHash_queryBound_atOtherAddress parameter
          (.topMerkle targetLevel targetNode) (.topMerkle ⟨levels, hlevel⟩ node)
          (Concrete.nodePayload left right) heq

/-- The top tree queries no top message digest address. -/
theorem Concrete.topTreeNode_queryBound_zero_topEncoding
    (parameter : PublicParameter) (topSecret : TopIndex → ChainIndex → Digest)
    (key : TopIndex) (levels : Nat) (node : TopNode) :
    (Concrete.topTreeNode parameter topSecret levels node :
      OracleComp HashSpec Digest).IsQueryBoundP (AtHashAddress parameter (.topEncoding key)) 0 := by
  induction levels generalizing node with
  | zero =>
      rw [Concrete.topTreeNode, Concrete.topLeafAt]
      refine OracleComp.isQueryBoundP_bind (m := 0) ?_ fun endpoints _ =>
        Concrete.tweakableHash_queryBound_atOtherAddress parameter _ (.topLeaf node)
          (Concrete.leafPayload endpoints) (by simp)
      rw [Concrete.topOneTimePublicKey]
      refine Concrete.sequenceFin_queryBound_zero _ _ fun chain => ?_
      apply Concrete.topChainWalk_queryBound_zero_of_avoids
      intro offset _ hvalid heq
      cases heq
  | succ levels ih =>
      rw [Concrete.topTreeNode]
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) fun left _ => ?_
      refine OracleComp.isQueryBoundP_bind (m := 0) (ih _) fun right _ => ?_
      split
      · exact Concrete.tweakableHash_queryBound_atOtherAddress parameter _ _ _ (by simp)
      · simp

/-! ### Key generation -/

theorem Concrete.topSignFrom_queryBound_zero_of_not_encoding
    (parameter : PublicParameter) (target : HashDomain)
    (htarget : ∀ key, HashDomain.topEncoding key ≠ target)
    (key : TopIndex) (root : Digest) (base : Randomness) (attempts trial : Nat) :
    (Concrete.topSignFrom parameter key root base attempts trial :
      OracleComp HashSpec (Option (Randomness × Encoding))).IsQueryBoundP
        (AtHashAddress parameter target) 0 := by
  induction attempts generalizing trial with
  | zero => simp [Concrete.topSignFrom]
  | succ attempts ih =>
      rw [Concrete.topSignFrom]
      refine OracleComp.isQueryBoundP_bind (m := 0)
        (Concrete.tweakableHash_queryBound_atOtherAddress parameter target _ _ (htarget key)) ?_
      intro digest _
      split
      · simp
      · exact ih _

/-- Key generation's honest computation queries a top chain, leaf or Merkle address only in its
top tree. -/
theorem Concrete.honestKeygen_queryBound_of_topTree
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (target : HashDomain) (htop : target.isTop = true)
    (htarget : ∀ key, HashDomain.topEncoding key ≠ target) (n : Nat)
    (htree : (Concrete.topTreeNode parameter topSecret treeHeight Concrete.rootNode :
      OracleComp HashSpec Digest).IsQueryBoundP (AtHashAddress parameter target) n) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP (AtHashAddress parameter target) n := by
  have hbottom : RejectsBottomTree parameter (AtHashAddress parameter target) := by
    intro domain payload hdomain _ hat
    rw [atHashAddress_tweakableHashInput_iff] at hat
    subst hat
    simp [hdomain] at htop
  unfold Concrete.honestKeygen
  refine OracleComp.IsQueryBoundP.mono (n := 0 + (n + 0))
    (OracleComp.isQueryBoundP_bind
      (Concrete.sequenceFin_queryBound_zero _ _ fun key => ?_) fun _ _ =>
      OracleComp.isQueryBoundP_bind htree fun _ _ => OracleComp.isQueryBoundP_pure _ _ _)
    (by omega)
  exact OracleComp.isQueryBoundP_bind (m := 0)
    (Concrete.treeNode_queryBound_zero_of_rejectsBottomTree parameter _ hbottom secret _ _)
    fun root _ => OracleComp.isQueryBoundP_bind (m := 0) (by simp) fun base _ =>
      Concrete.topSignFrom_queryBound_zero_of_not_encoding parameter target htarget key root base
        _ 0

theorem topSubtreeValid_rootNode : TopSubtreeValid treeHeight Concrete.rootNode := by
  simp [TopSubtreeValid, Concrete.rootNode, topLifetime]

theorem Concrete.honestKeygen_queryBound_topChainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (key : TopIndex) (chain : ChainIndex) (step : ChainStep) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP (AtHashAddress parameter (.topChain key chain step)) 1 :=
  Concrete.honestKeygen_queryBound_of_topTree parameter secret topSecret topBase _ rfl
    (by simp) 1 ((Concrete.topTreeNode_queryBound_keyAddress parameter topSecret key _
      (fun leafKey => Concrete.topLeafAt_queryBound_chainAddress parameter topSecret leafKey key
        chain step) (by simp) treeHeight Concrete.rootNode le_rfl topSubtreeValid_rootNode).mono
      (by split <;> omega))

theorem Concrete.honestKeygen_queryBound_topLeafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (key : TopIndex) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP (AtHashAddress parameter (.topLeaf key)) 1 :=
  Concrete.honestKeygen_queryBound_of_topTree parameter secret topSecret topBase _ rfl
    (by simp) 1 ((Concrete.topTreeNode_queryBound_keyAddress parameter topSecret key _
      (fun leafKey => Concrete.topLeafAt_queryBound_leafAddress parameter topSecret leafKey key)
      (by simp) treeHeight Concrete.rootNode le_rfl topSubtreeValid_rootNode).mono
      (by split <;> omega))

theorem Concrete.honestKeygen_queryBound_topMerkleAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (level : MerkleLevel) (node : TopNode) :
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _).IsQueryBoundP (AtHashAddress parameter (.topMerkle level node)) 1 :=
  Concrete.honestKeygen_queryBound_of_topTree parameter secret topSecret topBase _ rfl
    (by simp) 1 ((Concrete.topTreeNode_queryBound_merkleAddress parameter topSecret level node
      treeHeight Concrete.rootNode le_rfl topSubtreeValid_rootNode).mono (by split <;> omega))

end XmssSecurity
end

end

-- XmssSecurity/Proof/TopKeygenFacts.lean
section

@[expose] public section

/-!
# Key generation's top layer

Top counterparts of the bottom facts of `TreeQueryBound` and `KeygenCache`: key generation queries
each top chain-step address at most once.
-/

open OracleComp OracleSpec

namespace XmssSecurity

attribute [local irreducible] Concrete.topTreeNode

/-- A supported execution of key generation's honest computation from an empty cache contains at
most one input at each top chain-step address. -/
theorem Concrete.CacheReplay.honestKeygen_cache_unique_topChainAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (result : Digest × (TopIndex → Option (Randomness × Encoding))) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅))
    (targetKey : TopIndex) (targetChain : ChainIndex) (targetStep : ChainStep)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress parameter (.topChain targetKey targetChain targetStep) left)
    (hrightP : AtHashAddress parameter (.topChain targetKey targetChain targetStep) right)
    (hleft : cache left = some leftOutput)
    (hright : cache right = some rightOutput) :
    left = right :=
  Concrete.CacheReplay.cache_unique_of_query_bound_one
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _)
    (AtHashAddress parameter (.topChain targetKey targetChain targetStep)) ∅ cache result
    (Concrete.honestKeygen_queryBound_topChainAddress parameter secret topSecret topBase targetKey
      targetChain targetStep)
    (by simp) hmem left right leftOutput rightOutput hleftP hrightP hleft hright

theorem Concrete.keygen_cache_unique_keyChainAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (chain : ChainIndex) (step : ChainStep)
    (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter (key.chainDomain chain step) left)
    (hrightP : AtHashAddress keyResult.1.2.parameter (key.chainDomain chain step) right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  cases key with
  | inl leafIndex =>
      exact Concrete.keygen_cache_unique_chainAddress keyResult hmem leafIndex chain step
        left right leftOutput rightOutput hleftP hrightP hleft hright
  | inr key =>
      obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
        Concrete.keygen_support_rootTree keyResult hmem
      rw [hkey] at hleftP hrightP
      exact Concrete.CacheReplay.honestKeygen_cache_unique_topChainAddress parameter secret
        topSecret topBase root keyResult.2 hroot key chain step left right leftOutput rightOutput
        hleftP hrightP hleft hright

/-- A supported execution of key generation's honest computation from an empty cache contains at
most one input at each top leaf address. -/
theorem Concrete.CacheReplay.honestKeygen_cache_unique_topLeafAddress
    (parameter : PublicParameter) (secret : LeafIndex → ChainIndex → Digest)
    (topSecret : TopIndex → ChainIndex → Digest) (topBase : TopIndex → Randomness)
    (result : Digest × (TopIndex → Option (Randomness × Encoding))) (cache : QueryCache HashSpec)
    (hmem : (result, cache) ∈ support
      ((simulateQ randomOracle
        (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
          OracleComp HashSpec _)).run ∅))
    (targetKey : TopIndex) (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress parameter (.topLeaf targetKey) left)
    (hrightP : AtHashAddress parameter (.topLeaf targetKey) right)
    (hleft : cache left = some leftOutput)
    (hright : cache right = some rightOutput) :
    left = right :=
  Concrete.CacheReplay.cache_unique_of_query_bound_one
    (Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) :
      OracleComp HashSpec _)
    (AtHashAddress parameter (.topLeaf targetKey)) ∅ cache result
    (Concrete.honestKeygen_queryBound_topLeafAddress parameter secret topSecret topBase targetKey)
    (by simp) hmem left right leftOutput rightOutput hleftP hrightP hleft hright

/-- Key generation's cache holds the honest leaf of every one-time key of both layers. -/
theorem Concrete.keygen_cache_has_keyLeafInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) :
    ∃ output,
      keyResult.2 (Concrete.CacheView.keyLeafInput keyResult.1.2.parameter key
        (Concrete.CacheReplay.keyOneTimePublicKey keyResult.2 keyResult.1.2.parameter
          keyResult.1.2.keyChainStart key)) = some output := by
  cases key with
  | inl leafIndex => exact Concrete.keygen_cache_has_leafInput keyResult hmem leafIndex
  | inr key =>
      obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
        Concrete.keygen_support_rootTree keyResult hmem
      rw [hkey]
      obtain ⟨beforeCache, afterCache, value, hrun, hafter⟩ :=
        Concrete.CacheReplay.honestKeygen_runsBelow_topTreeNode hroot 0 key (by omega)
          (by rw [Nat.sub_zero]; exact key.isLt)
      rw [Concrete.topTreeNode, Concrete.topLeafAt] at hrun
      obtain ⟨endpoints, middleCache, hendpoints, hleaf, hmiddleLe⟩ :=
        Concrete.CacheReplay.runsBelow_bind_left hrun
      obtain ⟨output, hcached, _⟩ := Concrete.CacheReplay.tweakableHash_query_cached parameter
        (.topLeaf key) (Concrete.leafPayload endpoints) middleCache afterCache value hleaf
      have hreplay := Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
        (Concrete.topOneTimePublicKey parameter topSecret key :
          OracleComp HashSpec (ChainIndex → Digest))
        beforeCache middleCache keyResult.2 endpoints hendpoints (hmiddleLe.trans hafter)
      have hendpointsEq : endpoints = Concrete.CacheReplay.topOneTimePublicKey keyResult.2
          parameter topSecret key := by
        rw [← hreplay]
        funext chain
        simp [Concrete.topOneTimePublicKey, Concrete.CacheReplay.topOneTimePublicKey]
      refine ⟨output, ?_⟩
      have h := hafter hcached
      rw [hendpointsEq] at h
      exact h

theorem Concrete.keygen_cache_unique_keyLeafAddress
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (left right : HashInput) (leftOutput rightOutput : HashOutput)
    (hleftP : AtHashAddress keyResult.1.2.parameter key.leafDomain left)
    (hrightP : AtHashAddress keyResult.1.2.parameter key.leafDomain right)
    (hleft : keyResult.2 left = some leftOutput)
    (hright : keyResult.2 right = some rightOutput) :
    left = right := by
  cases key with
  | inl leafIndex =>
      exact Concrete.keygen_cache_unique_leafAddress keyResult hmem leafIndex
        left right leftOutput rightOutput hleftP hrightP hleft hright
  | inr key =>
      obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
        Concrete.keygen_support_rootTree keyResult hmem
      rw [hkey] at hleftP hrightP
      exact Concrete.CacheReplay.honestKeygen_cache_unique_topLeafAddress parameter secret
        topSecret topBase root keyResult.2 hroot key left right leftOutput rightOutput
        hleftP hrightP hleft hright

/-- A distinct leaf payload at a one-time key's leaf address is absent after key generation. -/
theorem Concrete.keygen_cache_keyLeafInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (endpoints : ChainIndex → Digest)
    (hne : endpoints ≠ Concrete.CacheReplay.keyOneTimePublicKey keyResult.2
      keyResult.1.2.parameter keyResult.1.2.keyChainStart key) :
    keyResult.2 (Concrete.CacheView.keyLeafInput keyResult.1.2.parameter key endpoints) =
      none := by
  cases key with
  | inl leafIndex =>
      exact Concrete.keygen_cache_leafInput_eq_none_of_ne keyResult hmem leafIndex endpoints hne
  | inr key =>
      obtain ⟨honestOutput, hhonest⟩ := Concrete.keygen_cache_has_keyLeafInput keyResult hmem
        (.inr key)
      cases hforged : keyResult.2
          (Concrete.CacheView.keyLeafInput keyResult.1.2.parameter (.inr key) endpoints) with
      | none => rfl
      | some forgedOutput =>
          exfalso
          apply hne
          obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
            Concrete.keygen_support_rootTree keyResult hmem
          have hparameter : keyResult.1.2.parameter = parameter := by rw [hkey]; rfl
          have heq := Concrete.CacheReplay.honestKeygen_cache_unique_topLeafAddress parameter
            secret topSecret topBase root keyResult.2 hroot key _ _ forgedOutput honestOutput
            (by rw [← hparameter]; exact (atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl)
            (by rw [← hparameter]; exact (atHashAddress_tweakableHashInput_iff _ _ _ _).2 rfl)
            hforged hhonest
          exact ((Concrete.CacheView.keyLeafInput_eq_iff _ _ _ _ _).mp heq).2

end XmssSecurity
end

end

-- XmssSecurity/Proof/WinningEventReduction.lean
section

@[expose] public section

/-!
# Bad events on a winning outcome

`WinningOutcomeBadEventOccurs` is a classified bad event on an outcome that wins the game. It keeps
what winning gives: a valid signing transcript, hence at most `lifetime` signatures and one per leaf
index (`SigningTranscript.returned_eq_of_same_leafIndex`), and a forged encoding hash that decodes
(`WinningOutcomeBadEventOccurs.forgery_decode`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

/-- A classified bad event on an execution that actually wins the signature game. Keeping the winning condition exposes transcript validity without weakening the deterministic classification. -/
def WinningOutcomeBadEventOccurs (cache : QueryCache HashSpec)
    (outcome : GameOutcome) (event : BadEvent) : Prop :=
  outcome.won = true ∧ OutcomeBadEventOccurs cache outcome event

theorem SigningTranscript.length_le_lifetime {log : QueryLog SigningSpec}
    (hvalid : SigningTranscript.Valid log) :
    log.length ≤ lifetime := by
  unfold SigningTranscript.Valid at hvalid
  simpa using List.Nodup.length_le_card hvalid

theorem SigningTranscript.returned_eq_of_same_leafIndex
    {log : QueryLog SigningSpec} {leftRequest rightRequest : SignRequest}
    {leftSignature rightSignature : Signature}
    (hvalid : SigningTranscript.Valid log)
    (hleft : SigningTranscript.Returned log leftRequest leftSignature)
    (hright : SigningTranscript.Returned log rightRequest rightSignature)
    (hleafIndex : leftRequest.leafIndex = rightRequest.leafIndex) :
    leftRequest = rightRequest ∧ leftSignature = rightSignature := by
  obtain ⟨leftEntry, hleftMem, hleftRequest, hleftSignature⟩ := hleft
  obtain ⟨rightEntry, hrightMem, hrightRequest, hrightSignature⟩ := hright
  unfold SigningTranscript.Valid at hvalid
  have hentry : leftEntry = rightEntry :=
    List.inj_on_of_nodup_map hvalid hleftMem hrightMem (by
      simpa only [hleftRequest, hrightRequest] using hleafIndex)
  subst rightEntry
  constructor
  · exact hleftRequest.symm.trans hrightRequest
  · have hoptions : some leftSignature = some rightSignature := by
      rw [← hleftSignature, ← hrightSignature]
    exact Option.some.inj hoptions

theorem WinningOutcomeBadEventOccurs.signingTranscript_valid
    {cache : QueryCache HashSpec} {outcome : GameOutcome} {event : BadEvent}
    (hevent : WinningOutcomeBadEventOccurs cache outcome event) :
    SigningTranscript.Valid outcome.signingLog :=
  ((GameOutcome.won_eq_true_iff outcome).mp hevent.1).1

theorem WinningOutcomeBadEventOccurs.signingLog_length_le_lifetime
    {cache : QueryCache HashSpec} {outcome : GameOutcome} {event : BadEvent}
    (hevent : WinningOutcomeBadEventOccurs cache outcome event) :
    outcome.signingLog.length ≤ lifetime :=
  SigningTranscript.length_le_lifetime hevent.signingTranscript_valid

theorem WinningOutcomeBadEventOccurs.forgery_decode
    {cache : QueryCache HashSpec} {outcome : GameOutcome} {event : BadEvent}
    (hevent : WinningOutcomeBadEventOccurs cache outcome event) :
    ∃ encoding, TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter
        outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) = some encoding := by
  rcases hevent.2.2 with hsame | hfresh
  · obtain ⟨request, signature, signedEncoding, forgedEncoding, hsignedDecode,
      hforgedDecode, hreturned, hleafIndex, hbad⟩ := hsame
    rw [hleafIndex] at hforgedDecode
    exact ⟨forgedEncoding, hforgedDecode⟩
  · obtain ⟨forgedEncoding, hvalid, hfreshLeafIndex, hforgedDecode, hbad⟩ := hfresh
    exact ⟨forgedEncoding, hforgedDecode⟩

end XmssSecurity
end

end

-- XmssSecurity/Proof/ChainHiddenTable.lean
section

@[expose] public section

/-!
# Chain coordinates, hidden and returned

A chain coordinate (`ChainValueIndex`) is a chain key of either layer and a digit;
`keygenChainValueTable` reads the honest chain values from key generation's cache, and
`returnedChainValueIndices` holds the coordinates the returned signatures send at a chain, with
every later coordinate on it. A winning chain event's forged coordinate precedes every returned one
at the forged leaf index (`WinningOutcomeBadEventOccurs.chain_coordinate_lt_returned`), so it is not
among them (`WinningOutcomeBadEventOccurs.forged_chain_coordinate_not_mem_returned`).
-/

open OracleSpec

namespace XmssSecurity

abbrev ChainValueIndex := ChainKey × Digit

def chainStepDigit (step : ChainStep) : Digit :=
  ⟨step.val, step.isLt.trans (by decide)⟩

noncomputable def keygenChainValueTable
    (keygenCache : QueryCache HashSpec) (secretKey : SecretKey)
    (chain : ChainIndex) : ChainValueIndex → Digest := fun index =>
  Wots.walk
    (Concrete.CacheView.keyChainStep keygenCache secretKey.parameter index.1 chain)
    0 index.2.val (secretKey.keyChainStart index.1 chain)

/-- The chain coordinate used by a winning chain event precedes the coordinate returned by every successful signature at the forged leaf index. -/
theorem WinningOutcomeBadEventOccurs.chain_coordinate_lt_returned
    {cache : QueryCache HashSpec} {outcome : GameOutcome} {chain : ChainIndex}
    (hevent : WinningOutcomeBadEventOccurs cache outcome (.chain chain))
    (forgedEncoding : Encoding)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter
        outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) =
      some forgedEncoding)
    (request : SignRequest) (signature : Signature) (signedEncoding : Encoding)
    (hreturned : SigningTranscript.Returned outcome.signingLog request signature)
    (hsignedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter request.leafIndex
        (request.message, signature.randomness)) = some signedEncoding)
    (hleafIndex : request.leafIndex = outcome.forgery.leafIndex) :
    forgedEncoding chain < signedEncoding chain := by
  rcases hevent.2.2 with hsame | hfresh
  · obtain ⟨eventRequest, eventSignature, eventSignedEncoding, eventForgedEncoding,
      heventSignedDecode, heventForgedDecode, heventReturned, heventLeafIndex,
      hchain⟩ := hsame
    have hreturnedEq := SigningTranscript.returned_eq_of_same_leafIndex
      hevent.signingTranscript_valid heventReturned hreturned
      (heventLeafIndex.trans hleafIndex.symm)
    obtain ⟨hrequest, hsignature⟩ := hreturnedEq
    subst request
    subst signature
    have hsignedEncoding : eventSignedEncoding = signedEncoding := by
      rw [heventSignedDecode] at hsignedDecode
      exact Option.some.inj hsignedDecode
    have hforgedEncoding : eventForgedEncoding = forgedEncoding := by
      rw [heventLeafIndex] at heventForgedDecode
      rw [heventForgedDecode] at hforgedDecode
      exact Option.some.inj hforgedDecode
    change Wots.IsBackwardWitnessAt
      (fun candidateChain => Concrete.CacheView.chainStep cache
        outcome.secretKey.parameter eventRequest.leafIndex candidateChain)
      eventSignedEncoding eventForgedEncoding eventSignature.chainValue
      outcome.forgery.signature.chainValue chain at hchain
    rw [← hsignedEncoding, ← hforgedEncoding]
    exact hchain.1
  · obtain ⟨_eventForgedEncoding, _hvalid, hunsigned, _hdecode, _hchain⟩ := hfresh
    exact (hunsigned ⟨request, signature, hreturned, hleafIndex⟩).elim

/-- The coordinates a returned signature sends at a chain of either layer: the bottom one at its
leaf index and the top one of its bottom tree. -/
def ReturnedChainValueIndex
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) (index : ChainValueIndex) : Prop :=
  (∃ request signature encoding,
    SigningTranscript.Returned log request signature ∧
      TargetSum.decodeDigest
        (Concrete.CacheView.encodingHash cache secretKey.parameter request.leafIndex
          (request.message, signature.randomness)) = some encoding ∧
      index.1 = .inl request.leafIndex ∧ encoding chain ≤ index.2) ∨
  (∃ request signature randomness topEncoding,
    SigningTranscript.Returned log request signature ∧
      secretKey.topSigned (topKeyOf request.leafIndex) = some (randomness, topEncoding) ∧
      index.1 = .inr (topKeyOf request.leafIndex) ∧ topEncoding chain ≤ index.2)

/-- Coordinates sent by the signer, together with every later coordinate that can be derived by walking the chain forward. -/
noncomputable def returnedChainValueIndices
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) : Finset ChainValueIndex := by
  classical
  exact Finset.univ.filter (ReturnedChainValueIndex cache secretKey log chain)

@[simp]
theorem mem_returnedChainValueIndices_iff
    (cache : QueryCache HashSpec) (secretKey : SecretKey)
    (log : QueryLog SigningSpec) (chain : ChainIndex) (index : ChainValueIndex) :
    index ∈ returnedChainValueIndices cache secretKey log chain ↔
      ReturnedChainValueIndex cache secretKey log chain index := by
  classical
  simp only [returnedChainValueIndices, Finset.mem_filter, Finset.mem_univ, true_and]

set_option linter.constructorNameAsVariable false in
theorem WinningOutcomeBadEventOccurs.forged_chain_coordinate_not_mem_returned
    {cache : QueryCache HashSpec} {outcome : GameOutcome} {chain : ChainIndex}
    (hevent : WinningOutcomeBadEventOccurs cache outcome (.chain chain))
    (forgedEncoding : Encoding)
    (hforgedDecode : TargetSum.decodeDigest
      (Concrete.CacheView.encodingHash cache outcome.secretKey.parameter
        outcome.forgery.leafIndex
        (outcome.forgery.message, outcome.forgery.signature.randomness)) =
      some forgedEncoding) :
    (.inl outcome.forgery.leafIndex, forgedEncoding chain) ∉
      returnedChainValueIndices cache outcome.secretKey outcome.signingLog chain := by
  intro hmem
  rw [mem_returnedChainValueIndices_iff] at hmem
  rcases hmem with ⟨request, signature, signedEncoding, hreturned, hsignedDecode,
    hleafIndex, hdigit⟩ | ⟨_, _, _, _, _, _, hkey, _⟩
  swap
  · cases hkey
  have hleafIndex : request.leafIndex = outcome.forgery.leafIndex :=
    (Sum.inl_injective hleafIndex).symm
  have hbackward := hevent.chain_coordinate_lt_returned forgedEncoding
    hforgedDecode request signature signedEncoding hreturned hsignedDecode hleafIndex
  exact (not_lt_of_ge hdigit) hbackward

end XmssSecurity
end

end

-- XmssSecurity/Proof/ChainOraclePresampling.lean
section

@[expose] public section

/-!
# Presampling the chains of key generation

Key generation walks every chain of both layers from its start (`CoversKeyChains`), so a run of it
equals in distribution the run that first computes one chain's trajectory and then runs key
generation from the warmed cache (`evalDist_run_eq_chainTrajectory_then`), and likewise for the
same chain of each key in a list (`evalDist_run_eq_fixedSeedTrajectories_then`). Key generation's
cache holds each honest chain step's input and no other at its address (`Concrete.keygen_cache_has_chainInput`,
`Concrete.keygen_cache_chainInput_eq_none_of_ne`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity.Concrete.CacheReplay

attribute [local irreducible] Concrete.topTreeNode

@[simp]
theorem eval_keyChainWalk (cache : QueryCache HashSpec)
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    evalWithAnswerFn (answerFn cache)
      (Concrete.keyChainWalk parameter key chain position steps value :
        OracleComp HashSpec Digest) =
      Wots.walk (CacheView.keyChainStep cache parameter key chain) position steps value := by
  cases key with
  | inl leafIndex =>
      rw [Concrete.keyChainWalk_inl, eval_chainWalk]
      rfl
  | inr key =>
      rw [Concrete.keyChainWalk_inr, eval_topChainWalk]
      rfl

theorem keyChainWalk_query_cached_in_largerCache
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) (offset : Nat)
    (hoffset : offset < steps)
    (hposition : position + offset < chainLength - 1)
    (initialCache resultCache largerCache : QueryCache HashSpec) (digest : Digest)
    (hmem : (digest, resultCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.keyChainWalk parameter key chain position steps value :
          OracleComp HashSpec Digest)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ output, largerCache
      (Concrete.CacheView.keyChainInput parameter key chain
        ⟨position + offset, hposition⟩
        (Wots.walk (Concrete.CacheView.keyChainStep largerCache parameter key chain)
          position offset value)) = some output := by
  induction steps generalizing offset initialCache resultCache digest with
  | zero => omega
  | succ steps ih =>
      rw [Concrete.keyChainWalk, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨previous, middleCache⟩, hprefix, hrest⟩ := hmem
      have hmiddleLe : middleCache ≤ resultCache :=
        randomOracle_cache_le
          (if hlast : position + steps < chainLength - 1 then
            Concrete.keyChainHash parameter key chain ⟨position + steps, hlast⟩ previous
          else pure 0 : OracleComp HashSpec Digest)
          middleCache (digest, resultCache) hrest
      by_cases hbefore : offset < steps
      · exact ih offset hbefore hposition initialCache middleCache previous hprefix
          (hmiddleLe.trans hle)
      · have hoffsetEq : offset = steps := by omega
        subst offset
        simp only [hposition, ↓reduceDIte] at hrest
        obtain ⟨output, hcached, _⟩ := tweakableHash_query_cached parameter
          (key.chainDomain chain ⟨position + steps, hposition⟩)
          (Concrete.digestBytes previous) middleCache resultCache digest hrest
        have hprevious := eval_answerFn_largerCache_eq_of_mem_support
          (Concrete.keyChainWalk parameter key chain position steps value :
            OracleComp HashSpec Digest)
          initialCache middleCache largerCache previous hprefix (hmiddleLe.trans hle)
        rw [eval_keyChainWalk] at hprevious
        refine ⟨output, ?_⟩
        rw [hprevious]
        exact hle hcached

theorem sequenceFin_component_support_in_largerCache {α : Type _} {n : Nat}
    (computation : Fin n → OracleComp HashSpec α) (target : Fin n)
    (initialCache resultCache largerCache : QueryCache HashSpec) (values : Fin n → α)
    (hmem : (values, resultCache) ∈ support
      ((simulateQ randomOracle (Concrete.sequenceFin computation)).run initialCache))
    (hle : resultCache ≤ largerCache) :
    ∃ beforeCache afterCache value,
      (value, afterCache) ∈ support
        ((simulateQ randomOracle (computation target)).run beforeCache) ∧
      afterCache ≤ largerCache := by
  induction n generalizing initialCache resultCache largerCache with
  | zero => exact Fin.elim0 target
  | succ n ih =>
      rw [Concrete.sequenceFin, simulateQ_bind, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨head, headCache⟩, hhead, hrest⟩ := hmem
      obtain rfl | ⟨tailTarget, rfl⟩ := target.eq_zero_or_eq_succ
      · have hheadLe : headCache ≤ largerCache :=
          (randomOracle_cache_le
            (do
              let tail ← Concrete.sequenceFin fun index : Fin n => computation index.succ
              pure (Fin.cases head tail) : OracleComp HashSpec (Fin (n + 1) → α))
            headCache (values, resultCache) hrest).trans hle
        exact ⟨initialCache, headCache, head, hhead, hheadLe⟩
      · rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hrest
        obtain ⟨⟨tail, tailCache⟩, htail, hfinal⟩ := hrest
        simp only [simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hfinal
        cases hfinal
        exact ih (fun index => computation index.succ) tailTarget headCache resultCache
          largerCache tail htail hle

/-- A chain walk that ran below a cache has its every step's input cached there. -/
theorem RunsBelow.keyChainInput_cached
    {parameter : PublicParameter} {key : ChainKey} {chain : ChainIndex} {steps : Nat}
    {value : Digest} {cache : QueryCache HashSpec}
    (hrun : RunsBelow (Concrete.keyChainWalk parameter key chain 0 steps value :
      OracleComp HashSpec Digest) cache)
    (step : ChainStep) (hstep : step.val < steps) :
    ∃ output, cache
      (Concrete.CacheView.keyChainInput parameter key chain step
        (Wots.walk (Concrete.CacheView.keyChainStep cache parameter key chain)
          0 step.val value)) = some output := by
  obtain ⟨beforeCache, afterCache, digest, hmem, hafter⟩ := hrun
  have h := keyChainWalk_query_cached_in_largerCache parameter key chain 0 steps value
    step.val hstep (by simp) beforeCache afterCache cache digest hmem hafter
  have hstepEq : (⟨0 + step.val, by simp⟩ : ChainStep) = step :=
    Fin.ext (by simp)
  rw [hstepEq] at h
  exact h

end XmssSecurity.Concrete.CacheReplay

namespace XmssSecurity

open Concrete.CacheReplay

/-- Key generation's honest computation from one start function for both layers' chains and fixed
top bases. -/
abbrev Concrete.honestKeygenFrom (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (topBase : TopIndex → Randomness) :
    OracleComp HashSpec (Digest × (TopIndex → Option (Randomness × Encoding))) :=
  Concrete.honestKeygen parameter (fun leafIndex => start (.inl leafIndex))
    (fun key => start (.inr key)) (fun key _ => pure (topBase key))

/-- Every run of a computation walks every chain of both layers from its start. -/
def CoversKeyChains {α : Type} (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (computation : OracleComp HashSpec α) : Prop :=
  ∀ initialCache result, result ∈ support ((simulateQ randomOracle computation).run initialCache) →
    ∀ key chain steps, steps ≤ chainLength - 1 →
      RunsBelow (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
        OracleComp HashSpec Digest) result.2

theorem honestKeygenFrom_coversKeyChains (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (topBase : TopIndex → Randomness) :
    CoversKeyChains parameter start (Concrete.honestKeygenFrom parameter start topBase) := by
  intro initialCache result hresult key chain steps hsteps
  cases key with
  | inl leafIndex =>
      rw [Concrete.keyChainWalk_inl]
      exact honestKeygen_runsBelow_chainWalk hresult leafIndex chain steps hsteps
  | inr key =>
      rw [Concrete.keyChainWalk_inr]
      exact honestKeygen_runsBelow_topChainWalk hresult key chain steps hsteps

theorem CoversKeyChains.input_cached {α : Type} {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {computation : OracleComp HashSpec α}
    (hcovers : CoversKeyChains parameter start computation)
    (initialCache : QueryCache HashSpec) (result : α × QueryCache HashSpec)
    (hresult : result ∈ support ((simulateQ randomOracle computation).run initialCache))
    (key : ChainKey) (chain : ChainIndex) (step : ChainStep) :
    ∃ output, result.2
      (Concrete.CacheView.keyChainInput parameter key chain step
        (Wots.walk (Concrete.CacheView.keyChainStep result.2 parameter key chain)
          0 step.val (start key chain))) = some output :=
  (hcovers initialCache result hresult key chain (step.val + 1) (by omega)).keyChainInput_cached
    step (by omega)

/-- A key generation result: its cache holds every chain step of both layers. -/
theorem Concrete.keygen_cache_has_chainInput
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (chain : ChainIndex) (step : ChainStep) :
    ∃ output, keyResult.2
      (Concrete.CacheView.keyChainInput keyResult.1.2.parameter key chain step
        (Wots.walk
          (Concrete.CacheView.keyChainStep keyResult.2 keyResult.1.2.parameter key chain)
          0 step.val (keyResult.1.2.keyChainStart key chain))) = some output := by
  obtain ⟨parameter, secret, topSecret, topBase, root, hkey, hroot⟩ :=
    Concrete.keygen_support_rootTree keyResult hmem
  rw [hkey]
  have hcovers := honestKeygenFrom_coversKeyChains parameter (Sum.elim secret topSecret) topBase
  -- Rewritten first: matching `hroot` against `hcovers` directly, the kernel unfolds `support`.
  have heq : Concrete.honestKeygenFrom parameter (Sum.elim secret topSecret) topBase =
      Concrete.honestKeygen parameter secret topSecret (fun key _ => pure (topBase key)) := rfl
  rw [heq] at hcovers
  exact hcovers.input_cached ∅ (root, keyResult.2) hroot key chain step

theorem Concrete.keygen_cache_chainInput_eq_none_of_ne
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (key : ChainKey) (chain : ChainIndex) (step : ChainStep) (value : Digest)
    (hne : value ≠ Wots.walk
      (Concrete.CacheView.keyChainStep keyResult.2 keyResult.1.2.parameter key chain)
      0 step.val (keyResult.1.2.keyChainStart key chain)) :
    keyResult.2
      (Concrete.CacheView.keyChainInput keyResult.1.2.parameter key chain step value) = none := by
  obtain ⟨honestOutput, hhonest⟩ :=
    Concrete.keygen_cache_has_chainInput keyResult hmem key chain step
  cases hcandidate : keyResult.2
      (Concrete.CacheView.keyChainInput keyResult.1.2.parameter key chain step value) with
  | none => rfl
  | some candidateOutput =>
      exfalso
      apply hne
      have heq := Concrete.keygen_cache_unique_keyChainAddress keyResult hmem key chain step
        _ _ candidateOutput honestOutput
        (Concrete.CacheView.keyChainInput_atHashAddress _ _ _ _ _)
        (Concrete.CacheView.keyChainInput_atHashAddress _ _ _ _ _) hcandidate hhonest
      exact ((Concrete.CacheView.keyChainInput_eq_iff _ _ _ _ _ _ _ _ _).mp heq).2.2.2

theorem Concrete.keygen_chainWalk_eq_of_cache_le
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hmem : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (largerCache : QueryCache HashSpec) (hle : keyResult.2 ≤ largerCache)
    (key : ChainKey) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1) :
    Wots.walk
        (Concrete.CacheView.keyChainStep keyResult.2 keyResult.1.2.parameter key chain)
        0 steps (keyResult.1.2.keyChainStart key chain) =
      Wots.walk
        (Concrete.CacheView.keyChainStep largerCache keyResult.1.2.parameter key chain)
        0 steps (keyResult.1.2.keyChainStart key chain) := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      have hstep : steps < chainLength - 1 := by omega
      have ih' := ih (by omega)
      obtain ⟨output, hcached⟩ := Concrete.keygen_cache_has_chainInput keyResult hmem
        key chain ⟨steps, hstep⟩
      have hcachedLarger := hle hcached
      rw [ih'] at hcached hcachedLarger
      simp only [Wots.walk, zero_add]
      rw [ih']
      rw [Concrete.CacheView.keyChainStep_eq _ _ _ _ _ _ hstep,
        Concrete.CacheView.keyChainStep_eq _ _ _ _ _ _ hstep]
      rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached,
        Concrete.CacheView.digestAt_eq_of_cache_eq_some hcachedLarger]

/-! ### Chain tables and their edges -/

abbrev ChainEdgeIndex := ChainKey × ChainStep

def chainTableEdgeInput
    (parameter : PublicParameter) (chain : ChainIndex)
    (table : ChainValueIndex → Digest) (edge : ChainEdgeIndex) : HashInput :=
  Concrete.CacheView.keyChainInput parameter edge.1 chain edge.2
    (table (edge.1, chainStepDigit edge.2))

def chainStepNextDigit (step : ChainStep) : Digit :=
  ⟨step.val + 1, by
    have hstep := step.isLt
    omega⟩

def chainTableEdgeTarget
    (table : ChainValueIndex → Digest) (edge : ChainEdgeIndex) : Digest :=
  table (edge.1, chainStepNextDigit edge.2)

def ChainTableSeedsMatch
    (secretKey : SecretKey) (chain : ChainIndex)
    (table : ChainValueIndex → Digest) : Prop :=
  ∀ key, secretKey.keyChainStart key chain = table (key, ⟨0, by simp [chainLength]⟩)

def ChainTableEdgesMatch
    (cache : QueryCache HashSpec) (parameter : PublicParameter)
    (chain : ChainIndex) (table : ChainValueIndex → Digest) : Prop :=
  ∀ edge, ∃ output,
    cache (chainTableEdgeInput parameter chain table edge) = some output ∧
      truncateHash output = chainTableEdgeTarget table edge

theorem ChainTableEdgesMatch.mono
    {cache larger : QueryCache HashSpec} {parameter : PublicParameter}
    {chain : ChainIndex} {table : ChainValueIndex → Digest}
    (hmatch : ChainTableEdgesMatch cache parameter chain table)
    (hle : cache ≤ larger) :
    ChainTableEdgesMatch larger parameter chain table := by
  intro edge
  obtain ⟨output, hcached, htarget⟩ := hmatch edge
  exact ⟨output, hle hcached, htarget⟩

theorem evalDist_listOfFn_uniform_eq_drawList (count : Nat) :
    (List.ofFn <$> ($ᵗ (Fin count → Digest))) =ᵈ
      (OracleComp.drawList ($ᵗ Digest) count) :=
  (evalDist_drawList_uniform_eq_uniformFunction Digest count).symm

theorem keygenChainValueTable_seedsMatch
    (cache : QueryCache HashSpec) (secretKey : SecretKey) (chain : ChainIndex) :
    ChainTableSeedsMatch secretKey chain
      (keygenChainValueTable cache secretKey chain) := by
  intro key
  simp [keygenChainValueTable]

theorem Concrete.keygenChainValueTable_edgesMatch
    (keyResult : (PublicKey × SecretKey) × QueryCache HashSpec)
    (hkeygen : keyResult ∈ support
      ((simulateQ romImpl Concrete.keygen).run ∅))
    (chain : ChainIndex) :
    ChainTableEdgesMatch keyResult.2 keyResult.1.2.parameter chain
      (keygenChainValueTable keyResult.2 keyResult.1.2 chain) := by
  intro edge
  obtain ⟨output, hcached⟩ :=
    Concrete.keygen_cache_has_chainInput keyResult hkeygen edge.1 chain edge.2
  refine ⟨output, ?_, ?_⟩
  · simpa [chainTableEdgeInput, keygenChainValueTable, chainStepDigit] using hcached
  · have hstep := Concrete.CacheView.keyChainStep_eq keyResult.2 keyResult.1.2.parameter
      edge.1 chain edge.2.val
      (Wots.walk (Concrete.CacheView.keyChainStep keyResult.2 keyResult.1.2.parameter
        edge.1 chain) 0 edge.2.val (keyResult.1.2.keyChainStart edge.1 chain)) edge.2.isLt
    rw [Concrete.CacheView.digestAt_eq_of_cache_eq_some hcached] at hstep
    simp only [chainTableEdgeTarget, keygenChainValueTable, chainStepNextDigit, Wots.walk,
      zero_add]
    exact hstep.symm

/-! ### Warming the chains -/

section Warm

variable {α : Type} (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
  (computation : OracleComp HashSpec α)

theorem evalDist_run_eq_keyChainHash_then
    (hcovers : CoversKeyChains parameter start computation)
    (key : ChainKey) (chain : ChainIndex) (steps : Nat) (previous : Digest)
    (initialCache prefixCache : QueryCache HashSpec)
    (hvalid : steps < chainLength - 1)
    (hprefix : (previous, prefixCache) ∈ support
      ((simulateQ randomOracle
        (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
          OracleComp HashSpec Digest)).run initialCache)) :
    ((simulateQ randomOracle computation).run prefixCache) =ᵈ
      ((simulateQ randomOracle
        (Concrete.keyChainHash parameter key chain ⟨steps, hvalid⟩ previous :
          OracleComp HashSpec Digest)).run prefixCache >>= fun hashResult =>
        (simulateQ randomOracle computation).run hashResult.2) := by
  let target := Concrete.CacheView.keyChainInput parameter key chain ⟨steps, hvalid⟩ previous
  have hcached : ∀ result ∈ support ((simulateQ randomOracle computation).run prefixCache),
      ∃ output, result.2 target = some output := by
    intro result hresult
    have hprefixLe := randomOracle_cache_le computation prefixCache result hresult
    have hreplay := eval_answerFn_largerCache_eq_of_mem_support
      (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
        OracleComp HashSpec Digest)
      initialCache prefixCache result.2 previous hprefix hprefixLe
    rw [eval_keyChainWalk] at hreplay
    obtain ⟨output, houtput⟩ :=
      hcovers.input_cached prefixCache result hresult key chain ⟨steps, hvalid⟩
    refine ⟨output, ?_⟩
    change result.2 (Concrete.CacheView.keyChainInput parameter key chain ⟨steps, hvalid⟩
      previous) = some output
    rw [← hreplay]
    exact houtput
  calc
    ((simulateQ randomOracle computation).run prefixCache) =ᵈ
        ((randomOracle (spec := HashSpec) target).run prefixCache >>= fun queryResult =>
          (simulateQ randomOracle computation).run queryResult.2) :=
      OracleComp.evalDist_randomOracle_run_eq_query_then_of_cached computation prefixCache
        target hcached
    _ = _ := by
      simp [Concrete.keyChainHash, Concrete.tweakableHash, Concrete.oracleHash,
        target, Concrete.CacheView.keyChainInput]

theorem evalDist_run_eq_keyChainWalk_then
    (hcovers : CoversKeyChains parameter start computation)
    (key : ChainKey) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1) (initialCache : QueryCache HashSpec) :
    ((simulateQ randomOracle computation).run initialCache) =ᵈ
      ((simulateQ randomOracle
        (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
          OracleComp HashSpec Digest)).run initialCache >>= fun chainResult =>
        (simulateQ randomOracle computation).run chainResult.2) := by
  induction steps generalizing initialCache with
  | zero => simp [Concrete.keyChainWalk]
  | succ steps ih =>
      have hvalid : steps < chainLength - 1 := by omega
      calc
        _ =ᵈ ((simulateQ randomOracle
              (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
                OracleComp HashSpec Digest)).run initialCache >>= fun prefixResult =>
              (simulateQ randomOracle computation).run prefixResult.2) :=
          ih (by omega) initialCache
        _ =ᵈ ((simulateQ randomOracle
              (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
                OracleComp HashSpec Digest)).run initialCache >>= fun prefixResult =>
              (simulateQ randomOracle
                (Concrete.keyChainHash parameter key chain ⟨steps, hvalid⟩
                  prefixResult.1 : OracleComp HashSpec Digest)).run
                    prefixResult.2 >>= fun hashResult =>
              (simulateQ randomOracle computation).run hashResult.2) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro prefixResult hprefix
          exact evalDist_run_eq_keyChainHash_then parameter start computation hcovers key chain
            steps prefixResult.1 initialCache prefixResult.2 hvalid hprefix
        _ = _ := by
          rw [Concrete.keyChainWalk, simulateQ_bind, StateT.run_bind]
          simp only [zero_add]
          simp only [hvalid, ↓reduceDIte, bind_assoc]

end Warm

theorem Concrete.chainTrajectory_back_map_eq_keyChainWalk
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position steps : Nat) (value : Digest) :
    Vector.back <$> Concrete.chainTrajectory parameter key chain position steps value =
      (Concrete.keyChainWalk parameter key chain position steps value :
        OracleComp HashSpec Digest) := by
  induction steps with
  | zero =>
      rw [Concrete.chainTrajectory_zero]
      simp only [map_pure, Concrete.keyChainWalk]
      simp [Vector.back_ofFn]
  | succ steps ih =>
      calc
        Vector.back <$>
            Concrete.chainTrajectory parameter key chain position (steps + 1) value =
            (Vector.back <$> Concrete.chainTrajectory parameter key chain
              position steps value) >>= fun previous =>
              if hvalid : position + steps < chainLength - 1 then
                Concrete.keyChainHash parameter key chain ⟨position + steps, hvalid⟩ previous
              else pure 0 := by
          rw [Concrete.chainTrajectory_succ]
          by_cases hvalid : position + steps < chainLength - 1
          · simp [hvalid, map_eq_bind_pure_comp, bind_assoc]
          · simp [hvalid, map_eq_bind_pure_comp, bind_assoc]
        _ = Concrete.keyChainWalk parameter key chain position (steps + 1) value := by
          rw [ih]
          rfl

theorem evalDist_chainTrajectory_run_cache_eq_keyChainWalk_run_cache
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position steps : Nat) (value : Digest)
    (initialCache : QueryCache HashSpec) :
    ((fun result : Vector Digest (steps + 1) × QueryCache HashSpec =>
      (result.1.back, result.2)) <$>
        (simulateQ randomOracle
          (Concrete.chainTrajectory parameter key chain position steps value)).run
            initialCache) =ᵈ
      ((simulateQ randomOracle
        (Concrete.keyChainWalk parameter key chain position steps value :
          OracleComp HashSpec Digest)).run initialCache) := by
  rw [← StateT.run_map]
  rw [← simulateQ_map]
  rw [Concrete.chainTrajectory_back_map_eq_keyChainWalk]

theorem evalDist_run_eq_chainTrajectory_then {α : Type} (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (computation : OracleComp HashSpec α)
    (hcovers : CoversKeyChains parameter start computation)
    (key : ChainKey) (chain : ChainIndex) (steps : Nat)
    (hsteps : steps ≤ chainLength - 1) (initialCache : QueryCache HashSpec) :
    ((simulateQ randomOracle computation).run initialCache) =ᵈ
      ((simulateQ randomOracle
        (Concrete.chainTrajectory parameter key chain 0 steps (start key chain))).run
          initialCache >>= fun trajectoryResult =>
        (simulateQ randomOracle computation).run trajectoryResult.2) := by
  calc
    _ =ᵈ ((simulateQ randomOracle
          (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
            OracleComp HashSpec Digest)).run initialCache >>= fun chainResult =>
          (simulateQ randomOracle computation).run chainResult.2) :=
      evalDist_run_eq_keyChainWalk_then parameter start computation hcovers key chain steps
        hsteps initialCache
    _ =ᵈ (((fun result : Vector Digest (steps + 1) × QueryCache HashSpec =>
          (result.1.back, result.2)) <$>
            (simulateQ randomOracle
              (Concrete.chainTrajectory parameter key chain 0 steps
                (start key chain))).run initialCache) >>= fun chainResult =>
          (simulateQ randomOracle computation).run chainResult.2) :=
      (evalDist_chainTrajectory_run_cache_eq_keyChainWalk_run_cache parameter key chain 0
        steps (start key chain) initialCache).symm.bind_left _
    _ = _ := by
      simp [map_eq_bind_pure_comp, bind_assoc]

noncomputable def Concrete.fixedSeedChainTrajectoriesFromCache
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    QueryCache HashSpec → List ChainKey →
      ProbComp (List (Vector Digest (steps + 1)) × QueryCache HashSpec)
  | cache, [] => pure ([], cache)
  | cache, key :: keys => do
      let first ← (simulateQ randomOracle
        (Concrete.chainTrajectory parameter key chain 0 steps (start key chain))).run cache
      let rest ← Concrete.fixedSeedChainTrajectoriesFromCache
        parameter start chain steps first.2 keys
      return (first.1 :: rest.1, rest.2)

@[simp]
theorem Concrete.fixedSeedChainTrajectoriesFromCache_nil
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (cache : QueryCache HashSpec) :
    Concrete.fixedSeedChainTrajectoriesFromCache parameter start chain steps
      cache [] = pure ([], cache) := rfl

theorem Concrete.fixedSeedChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (cache : QueryCache HashSpec)
    (key : ChainKey) (keys : List ChainKey) :
    Concrete.fixedSeedChainTrajectoriesFromCache parameter start chain steps
      cache (key :: keys) = (do
        let first ← (simulateQ randomOracle
          (Concrete.chainTrajectory parameter key chain 0 steps (start key chain))).run cache
        let rest ← Concrete.fixedSeedChainTrajectoriesFromCache
          parameter start chain steps first.2 keys
        return (first.1 :: rest.1, rest.2)) := rfl

theorem Concrete.fixedSeedChainTrajectoriesFromCache_support_info
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    ∀ (keys : List ChainKey) (cache : QueryCache HashSpec)
      (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec),
      result ∈ support
        (Concrete.fixedSeedChainTrajectoriesFromCache parameter start chain
          steps cache keys) →
      cache ≤ result.2 ∧ result.1.length = keys.length ∧
        List.Forall₂
          (fun key trajectory =>
            evalWithAnswerFn (Concrete.CacheReplay.answerFn result.2)
              (Concrete.chainTrajectory parameter key chain 0 steps
                (start key chain)) = trajectory)
          keys result.1 := by
  intro keys
  induction keys with
  | nil =>
      intro cache result hresult
      simp only [Concrete.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨le_rfl, rfl, List.Forall₂.nil⟩
  | cons key keys ih =>
      intro cache result hresult
      rw [Concrete.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      obtain ⟨hfirstCacheLe, hlength, hpairs⟩ := ih first.2 rest hrest
      constructor
      · exact (Concrete.CacheReplay.randomOracle_cache_le
          (Concrete.chainTrajectory parameter key chain 0 steps
            (start key chain)) cache first hfirst).trans hfirstCacheLe
      · constructor
        · simp [hlength]
        · apply List.Forall₂.cons
          · exact Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
              (Concrete.chainTrajectory parameter key chain 0 steps
                (start key chain)) cache first.2 rest.2 first.1 hfirst hfirstCacheLe
          · exact hpairs

theorem Concrete.fixedSeedChainTrajectoriesFromCache_replay_in_largerCache
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    ∀ (keys : List ChainKey) (cache : QueryCache HashSpec)
      (result : List (Vector Digest (steps + 1)) × QueryCache HashSpec)
      (largerCache : QueryCache HashSpec),
      result ∈ support
        (Concrete.fixedSeedChainTrajectoriesFromCache parameter start chain
          steps cache keys) →
      result.2 ≤ largerCache →
      List.Forall₂
        (fun key trajectory =>
          evalWithAnswerFn (Concrete.CacheReplay.answerFn largerCache)
            (Concrete.chainTrajectory parameter key chain 0 steps
              (start key chain)) = trajectory)
        keys result.1 := by
  intro keys
  induction keys with
  | nil =>
      intro cache result largerCache hresult _hle
      simp only [Concrete.fixedSeedChainTrajectoriesFromCache_nil,
        support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact List.Forall₂.nil
  | cons key keys ih =>
      intro cache result largerCache hresult hlarger
      rw [Concrete.fixedSeedChainTrajectoriesFromCache_cons,
        mem_support_bind_iff] at hresult
      obtain ⟨first, hfirst, hrest⟩ := hresult
      rw [mem_support_bind_iff] at hrest
      obtain ⟨rest, hrest, hpure⟩ := hrest
      simp only [support_pure, Set.mem_singleton_iff] at hpure
      subst result
      have hrestInfo :=
        Concrete.fixedSeedChainTrajectoriesFromCache_support_info parameter
          start chain steps keys first.2 rest hrest
      apply List.Forall₂.cons
      · exact Concrete.CacheReplay.eval_answerFn_largerCache_eq_of_mem_support
          (Concrete.chainTrajectory parameter key chain 0 steps
            (start key chain)) cache first.2 largerCache first.1 hfirst
            (hrestInfo.1.trans hlarger)
      · exact ih first.2 rest largerCache hrest hlarger

theorem evalDist_run_eq_fixedSeedTrajectories_then {α : Type} (parameter : PublicParameter)
    (start : ChainKey → ChainIndex → Digest) (computation : OracleComp HashSpec α)
    (hcovers : CoversKeyChains parameter start computation)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1)
    (keys : List ChainKey) (initialCache : QueryCache HashSpec) :
    ((simulateQ randomOracle computation).run initialCache) =ᵈ
      (Concrete.fixedSeedChainTrajectoriesFromCache
        parameter start chain steps initialCache keys >>= fun trajectoryResult =>
        (simulateQ randomOracle computation).run trajectoryResult.2) := by
  induction keys generalizing initialCache with
  | nil => simp
  | cons key keys ih =>
      calc
        _ =ᵈ ((simulateQ randomOracle
              (Concrete.chainTrajectory parameter key chain 0 steps
                (start key chain))).run initialCache >>= fun first =>
              (simulateQ randomOracle computation).run first.2) :=
          evalDist_run_eq_chainTrajectory_then parameter start computation hcovers key chain
            steps hsteps initialCache
        _ =ᵈ ((simulateQ randomOracle
              (Concrete.chainTrajectory parameter key chain 0 steps
                (start key chain))).run initialCache >>= fun first =>
              Concrete.fixedSeedChainTrajectoriesFromCache
                parameter start chain steps first.2 keys >>= fun rest =>
              (simulateQ randomOracle computation).run rest.2) := by
          apply EvalDistEq.bind_right
          intro first
          exact ih first.2
        _ = _ := by
          rw [Concrete.fixedSeedChainTrajectoriesFromCache_cons]
          simp only [bind_assoc, pure_bind]

end XmssSecurity

namespace XmssSecurity

theorem Concrete.simulateQ_keyChainHash_run (parameter : PublicParameter) (key : ChainKey)
    (chain : ChainIndex) (step : ChainStep) (value : Digest) (cache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Concrete.keyChainHash parameter key chain step value : OracleComp HashSpec Digest)).run cache =
      (fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
        (randomOracle (Concrete.CacheView.keyChainInput parameter key chain step value)).run cache := by
  simp only [Concrete.keyChainHash, Concrete.tweakableHash, Concrete.oracleHash,
    HasQuery.instOfMonadLift_query, bind_pure_comp, simulateQ_map, StateT.run_map, simulateQ_spec_query]
  rfl

theorem Concrete.simulateQ_encodingHash_run (parameter : PublicParameter) (leafIndex : LeafIndex)
    (message : Message) (randomness : Randomness) (cache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Concrete.encodingHash parameter leafIndex message randomness :
        OracleComp HashSpec Digest)).run cache =
      (fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
        (randomOracle (Concrete.CacheView.encodingInput parameter leafIndex
          (message, randomness))).run cache := by
  simp only [Concrete.encodingHash, Concrete.tweakableHash, Concrete.oracleHash,
    HasQuery.instOfMonadLift_query, bind_pure_comp, simulateQ_map, StateT.run_map, simulateQ_spec_query]
  rfl

end XmssSecurity
end

end

-- XmssSecurity/Proof/CausalKeygenCoupling.lean
section

@[expose] public section

/-!
# Programming fresh chain steps

Where the cache holds no query at a chain's addresses, walking the chain under the random oracle
(`Concrete.chainTrajectory`) equals in distribution sampling each step's output and programming it
into the cache (`programmedChainTrajectory`, `evalDist_chainTrajectory_eq_programmed`); likewise
for one chain index over a list of distinct chain keys
(`evalDist_fixedSeedChainTrajectories_eq_programmed`). `CappedGlobalKeygen` presamples every chain
with it.
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

theorem simulate_chainHash_run_of_fresh
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (value : Digest) (cache : QueryCache HashSpec)
    (habsent : cache
      (Concrete.CacheView.keyChainInput parameter key chain step value) = none) :
    (simulateQ randomOracle
      (Concrete.keyChainHash parameter key chain step value :
        OracleComp HashSpec Digest)).run cache =
      (fun output => (truncateHash output,
        cache.cacheQuery
          (Concrete.CacheView.keyChainInput parameter key chain step value)
          output)) <$> uniformHashOutput := by
  let input := Concrete.CacheView.keyChainInput parameter key chain step value
  rw [Concrete.simulateQ_keyChainHash_run]
  change (fun result : HashOutput × QueryCache HashSpec =>
      (truncateHash result.1, result.2)) <$> (randomOracle input).run cache = _
  rw [randomOracle_run_none_eq_uniformHashOutput _ _ habsent]
  simp [Functor.map_map]

noncomputable def programmedChainExtension {n : ℕ}
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec) :
    ProbComp (Vector Digest ((n + 1) + 1) × QueryCache HashSpec) := do
  let sampled ← Rom.sampledHashOutputWithDigest
  pure (values.push sampled.1,
    cache.cacheQuery
      (Concrete.CacheView.keyChainInput parameter key chain step values.back)
      sampled.2)

theorem evalDist_chainExtension_eq_programmed {n : ℕ}
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (step : ChainStep) (values : Vector Digest (n + 1))
    (cache : QueryCache HashSpec)
    (habsent : cache
      (Concrete.CacheView.keyChainInput parameter key chain step values.back) = none) :
    ((simulateQ randomOracle ((do
      let next ← Concrete.keyChainHash parameter key chain step values.back
      pure (values.push next)) :
        OracleComp HashSpec (Vector Digest ((n + 1) + 1)))).run
        cache) =ᵈ
    (programmedChainExtension parameter key chain step values cache) := by
  rw [simulateQ_bind, StateT.run_bind,
    simulate_chainHash_run_of_fresh parameter key chain step values.back
      cache habsent]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind,
    Function.comp_apply, simulateQ_pure, StateT.run_pure]
  unfold programmedChainExtension
  symm
  exact Rom.evalDist_sampledHashOutputWithDigest_bind_eq_uniform_bind
    (fun sampled => pure
      (values.push sampled.1,
        cache.cacheQuery
          (Concrete.CacheView.keyChainInput parameter key chain step values.back)
          sampled.2))

noncomputable def programmedChainTrajectory
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : (steps : Nat) → Digest → QueryCache HashSpec →
      ProbComp (Vector Digest (steps + 1) × QueryCache HashSpec)
  | 0, value, cache => pure (Vector.ofFn (fun _ => value), cache)
  | steps + 1, value, cache => do
      let prior ← programmedChainTrajectory parameter key chain position
        steps value cache
      if hvalid : position + steps < chainLength - 1 then
        programmedChainExtension parameter key chain ⟨position + steps, hvalid⟩
          prior.1 prior.2
      else
        pure (prior.1.push 0, prior.2)

theorem evalDist_chainTrajectory_eq_programmed
    (parameter : PublicParameter) (key : ChainKey) (chain : ChainIndex)
    (position : Nat) : ∀ (steps : Nat) (value : Digest)
      (cache : QueryCache HashSpec),
      position + steps ≤ chainLength - 1 →
      (∀ step : ChainStep, ∀ input,
        AtHashAddress parameter (key.chainDomain chain step) input →
          cache input = none) →
      ((simulateQ randomOracle
        (Concrete.chainTrajectory parameter key chain position steps value)).run
          cache) =ᵈ
      (programmedChainTrajectory parameter key chain position steps
        value cache) := by
  intro steps
  induction steps with
  | zero =>
      intro value cache _hsteps _habsent
      simp [Concrete.chainTrajectory_zero, programmedChainTrajectory]
  | succ steps ih =>
      intro value cache hsteps habsent
      have hvalid : position + steps < chainLength - 1 := by
        omega
      rw [Concrete.chainTrajectory_succ, programmedChainTrajectory]
      simp only [hvalid, ↓reduceDIte, simulateQ_bind, StateT.run_bind,
        simulateQ_pure, StateT.run_pure]
      let actualPrior := (simulateQ randomOracle
        (Concrete.chainTrajectory parameter key chain position steps value)).run
          cache
      let programmedPrior := programmedChainTrajectory parameter key chain
        position steps value cache
      let actualExtension := fun prior :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        (simulateQ randomOracle
          (Concrete.keyChainHash parameter key chain
            ⟨position + steps, hvalid⟩ prior.1.back :
            OracleComp HashSpec Digest)).run prior.2 >>= fun hashed =>
          pure (prior.1.push hashed.1, hashed.2)
      let programmedExtension := fun prior :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        programmedChainExtension parameter key chain
          ⟨position + steps, hvalid⟩ prior.1 prior.2
      change (actualPrior >>= actualExtension) =ᵈ
        (programmedPrior >>= programmedExtension)
      calc
        (actualPrior >>= actualExtension) =ᵈ
            (programmedPrior >>= actualExtension) :=
          (ih value cache (by omega) habsent).bind_left _
        _ =ᵈ (programmedPrior >>= programmedExtension) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro prior hprior
          have hpriorActual : prior ∈ support actualPrior :=
            (OracleComp.support_eq_of_evalDistEq
              (ih value cache (by omega) habsent)).symm.subset hprior
          have hfresh : prior.2
              (Concrete.CacheView.keyChainInput parameter key chain
                ⟨position + steps, hvalid⟩ prior.1.back) = none := by
            apply Concrete.CacheReplay.cache_none_of_zero_query_bound
              (Concrete.chainTrajectory parameter key chain position steps value)
              (Concrete.CacheView.keyChainInput parameter key chain
                ⟨position + steps, hvalid⟩ prior.1.back)
              cache prior.2 prior.1
            · apply OracleComp.IsQueryBoundP.of_imp
                (p' := AtHashAddress parameter
                  (key.chainDomain chain ⟨position + steps, hvalid⟩))
              · intro input heq
                subst input
                exact (atHashAddress_tweakableHashInput_iff
                  parameter _ _ _).2 rfl
              · apply Concrete.chainTrajectory_queryBound_zero_of_avoids
                intro offset hoffset hoffsetValid heq
                have hstep := (ChainKey.chainDomain_injective heq).2.2
                simp only [Fin.mk.injEq] at hstep
                omega
            · apply habsent ⟨position + steps, hvalid⟩
              exact (atHashAddress_tweakableHashInput_iff
                parameter _ _ _).2 rfl
            · exact hpriorActual
          simpa [actualExtension, programmedExtension, simulateQ_bind,
            StateT.run_bind, simulateQ_pure, StateT.run_pure] using
            (evalDist_chainExtension_eq_programmed parameter key chain
              ⟨position + steps, hvalid⟩ prior.1 prior.2 hfresh)

noncomputable def programmedFixedSeedChainTrajectoriesFromCache
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) :
    QueryCache HashSpec → List ChainKey →
      ProbComp (List (Vector Digest (steps + 1)) × QueryCache HashSpec)
  | cache, [] => pure ([], cache)
  | cache, key :: keys => do
      let first ← programmedChainTrajectory parameter key chain 0 steps
        (start key chain) cache
      let rest ← programmedFixedSeedChainTrajectoriesFromCache parameter start
        chain steps first.2 keys
      pure (first.1 :: rest.1, rest.2)

theorem programmedFixedSeedChainTrajectoriesFromCache_cons
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (cache : QueryCache HashSpec)
    (key : ChainKey) (keys : List ChainKey) :
    programmedFixedSeedChainTrajectoriesFromCache parameter start chain steps
      cache (key :: keys) = (do
        let first ← programmedChainTrajectory parameter key chain 0 steps
          (start key chain) cache
        let rest ← programmedFixedSeedChainTrajectoriesFromCache parameter start
          chain steps first.2 keys
        pure (first.1 :: rest.1, rest.2)) := rfl

theorem evalDist_fixedSeedChainTrajectories_eq_programmed
    (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    ∀ (keys : List ChainKey) (cache : QueryCache HashSpec),
      keys.Nodup →
      (∀ key ∈ keys, ∀ step : ChainStep, ∀ input,
        AtHashAddress parameter (key.chainDomain chain step) input →
          cache input = none) →
      (Concrete.fixedSeedChainTrajectoriesFromCache parameter start
        chain steps cache keys) =ᵈ
      (programmedFixedSeedChainTrajectoriesFromCache parameter start
        chain steps cache keys) := by
  intro keys
  induction keys with
  | nil =>
      intro cache _hnodup _habsent
      rfl
  | cons key keys ih =>
      intro cache hnodup habsent
      have hnotMem : key ∉ keys := (List.nodup_cons.mp hnodup).1
      have htailNodup : keys.Nodup := (List.nodup_cons.mp hnodup).2
      rw [Concrete.fixedSeedChainTrajectoriesFromCache_cons,
        programmedFixedSeedChainTrajectoriesFromCache_cons]
      let actualFirst := (simulateQ randomOracle
        (Concrete.chainTrajectory parameter key chain 0 steps
          (start key chain))).run cache
      let programmedFirst := programmedChainTrajectory parameter key chain 0
        steps (start key chain) cache
      let actualRest := fun first :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        Concrete.fixedSeedChainTrajectoriesFromCache parameter start chain
          steps first.2 keys >>= fun rest =>
        pure (first.1 :: rest.1, rest.2)
      let programmedRest := fun first :
          Vector Digest (steps + 1) × QueryCache HashSpec =>
        programmedFixedSeedChainTrajectoriesFromCache parameter start chain
          steps first.2 keys >>= fun rest =>
        pure (first.1 :: rest.1, rest.2)
      change (actualFirst >>= actualRest) =ᵈ
        (programmedFirst >>= programmedRest)
      have hfirst : (actualFirst) =ᵈ (programmedFirst) := by
        apply evalDist_chainTrajectory_eq_programmed parameter key chain 0
          steps (start key chain) cache
        · simpa using hsteps
        · intro step input haddress
          exact habsent key (by simp) step input haddress
      calc
        (actualFirst >>= actualRest) =ᵈ
            (programmedFirst >>= actualRest) :=
          hfirst.bind_left _
        _ =ᵈ (programmedFirst >>= programmedRest) := by
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro first hfirstProgrammed
          have hfirstActual : first ∈ support actualFirst :=
            (OracleComp.support_eq_of_evalDistEq hfirst).symm.subset hfirstProgrammed
          have htailAbsent : ∀ later ∈ keys, ∀ step : ChainStep, ∀ input,
              AtHashAddress parameter (later.chainDomain chain step) input →
                first.2 input = none := by
            intro later hlater step input haddress
            apply Concrete.CacheReplay.cache_none_of_zero_query_bound
              (Concrete.chainTrajectory parameter key chain 0 steps
                (start key chain)) input cache first.2 first.1
            · apply OracleComp.IsQueryBoundP.of_imp
                (p' := AtHashAddress parameter (later.chainDomain chain step))
              · intro candidate heq
                subst candidate
                exact haddress
              · apply Concrete.chainTrajectory_queryBound_zero_of_avoids
                intro offset hoffset hoffsetValid heq
                exact hnotMem ((ChainKey.chainDomain_injective heq).1 ▸ hlater)
            · exact habsent later (by simp [hlater]) step input haddress
            · exact hfirstActual
          have hrest := ih first.2 htailNodup htailAbsent
          simp only [actualRest, programmedRest]
          exact hrest.bind_left _

end XmssSecurity
end

end

-- XmssSecurity/Proof/CausalTreeCoupling.lean
section

@[expose] public section

/-!
# Coupling key generation over two chain tables

Once every chain of both layers is cached, key generation's remaining queries are leaves, Merkle
nodes and top digests. Two runs from caches holding different chain tables couple with equal outputs:
a leaf query is fresh on both sides or answered alike, and every other query has the same input.
-/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace XmssSecurity

open Concrete.CacheReplay

attribute [local irreducible] Concrete.topTreeNode

/-- Every chain prefix of both layers ran below the cache. -/
def ChainsWarm (parameter : PublicParameter) (start : ChainKey → ChainIndex → Digest)
    (cache : QueryCache HashSpec) : Prop :=
  ∀ key chain steps, steps ≤ chainLength - 1 →
    RunsBelow (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
      OracleComp HashSpec Digest) cache

theorem ChainsWarm.keyChainWalk_run_eq {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {warm cache : QueryCache HashSpec}
    (hwarm : ChainsWarm parameter start warm) (hle : warm ≤ cache)
    (key : ChainKey) (chain : ChainIndex) (steps : Nat) (hsteps : steps ≤ chainLength - 1) :
    (simulateQ randomOracle
      (Concrete.keyChainWalk parameter key chain 0 steps (start key chain) :
        OracleComp HashSpec Digest)).run cache =
      pure (Wots.walk (Concrete.CacheView.keyChainStep warm parameter key chain) 0 steps
        (start key chain), cache) := by
  rw [(hwarm key chain steps hsteps).run_eq cache hle, eval_keyChainWalk]

theorem ChainsWarm.keyOneTimePublicKey_eq {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {warm cache : QueryCache HashSpec}
    (hwarm : ChainsWarm parameter start warm) (hle : warm ≤ cache) (key : ChainKey) :
    keyOneTimePublicKey cache parameter start key =
      keyOneTimePublicKey warm parameter start key := by
  funext chain
  have heval := (hwarm key chain (chainLength - 1) le_rfl).eval_eq cache hle
  rw [eval_keyChainWalk, eval_keyChainWalk] at heval
  exact heval.symm

theorem sequenceFin_run_eq_pure
    {α : Type} {n : Nat} (computation : Fin n → OracleComp HashSpec α)
    (cache : QueryCache HashSpec) (values : Fin n → α)
    (hrun : ∀ index,
      (simulateQ randomOracle (computation index)).run cache =
        pure (values index, cache)) :
    (simulateQ randomOracle (Concrete.sequenceFin computation)).run cache =
      pure (values, cache) := by
  induction n with
  | zero =>
      have hvalues : (Fin.elim0 : Fin 0 → α) = values := by
        funext index
        exact Fin.elim0 index
      simp [Concrete.sequenceFin, hvalues]
  | succ n ih =>
      rw [Concrete.sequenceFin, simulateQ_bind, StateT.run_bind, hrun 0]
      simp only [pure_bind]
      rw [simulateQ_bind, StateT.run_bind,
        ih (fun index => computation index.succ)
          (fun index => values index.succ) (fun index => hrun index.succ)]
      simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      congr
      funext index
      exact Fin.cases rfl (fun _ => rfl) index

theorem ChainsWarm.oneTimePublicKey_run_eq {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {warm cache : QueryCache HashSpec}
    (hwarm : ChainsWarm parameter start warm) (hle : warm ≤ cache) (leafIndex : LeafIndex) :
    (simulateQ randomOracle
      (Concrete.oneTimePublicKey parameter (fun leafIndex => start (.inl leafIndex)) leafIndex :
        OracleComp HashSpec (ChainIndex → Digest))).run cache =
      pure (keyOneTimePublicKey warm parameter start (.inl leafIndex), cache) := by
  unfold Concrete.oneTimePublicKey
  apply sequenceFin_run_eq_pure
  intro chain
  rw [← Concrete.keyChainWalk_inl]
  exact hwarm.keyChainWalk_run_eq hle (.inl leafIndex) chain (chainLength - 1) le_rfl

theorem ChainsWarm.topOneTimePublicKey_run_eq {parameter : PublicParameter}
    {start : ChainKey → ChainIndex → Digest} {warm cache : QueryCache HashSpec}
    (hwarm : ChainsWarm parameter start warm) (hle : warm ≤ cache) (key : TopIndex) :
    (simulateQ randomOracle
      (Concrete.topOneTimePublicKey parameter (fun key => start (.inr key)) key :
        OracleComp HashSpec (ChainIndex → Digest))).run cache =
      pure (keyOneTimePublicKey warm parameter start (.inr key), cache) := by
  unfold Concrete.topOneTimePublicKey
  apply sequenceFin_run_eq_pure
  intro chain
  rw [← Concrete.keyChainWalk_inr]
  exact hwarm.keyChainWalk_run_eq hle (.inr key) chain (chainLength - 1) le_rfl

structure GlobalTreeCacheCorrespondence
    (parameter : PublicParameter)
    (leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest)
    (leftCache rightCache : QueryCache HashSpec) : Prop where
  merkle : HashCachesAgreeOn (MerkleHashInput parameter) leftCache rightCache
  leaves : LeafCacheOutputsCorrespond parameter leftEndpoints rightEndpoints
    leftCache rightCache

theorem GlobalTreeCacheCorrespondence.cacheQuery_retained
    {parameter : PublicParameter}
    {leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest}
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      leftCache rightCache)
    (input : HashInput) (hinput : MerkleHashInput parameter input) (output : HashOutput) :
    GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      (leftCache.cacheQuery input output) (rightCache.cacheQuery input output) := by
  constructor
  · exact hrel.merkle.cacheQuery (MerkleHashInput parameter) leftCache rightCache _ output
  · apply hrel.leaves.cacheQuery_distinct
    · intro key
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput
    · intro key
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput

theorem GlobalTreeCacheCorrespondence.cacheQuery_leafPair
    {parameter : PublicParameter}
    {leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest}
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      leftCache rightCache)
    (key : ChainKey) (output : HashOutput) :
    GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints
      (leftCache.cacheQuery
        (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key)) output)
      (rightCache.cacheQuery
        (Concrete.CacheView.keyLeafInput parameter key (rightEndpoints key)) output) := by
  constructor
  · apply HashCachesAgreeOn.cacheQuery_distinct
      (MerkleHashInput parameter) leftCache rightCache hrel.merkle
    · intro input hinput
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput
    · intro input hinput
      exact merkleHashInput_ne_keyLeafInput parameter key _ input hinput
  · exact hrel.leaves.cacheQuery_pair parameter leftEndpoints rightEndpoints
      leftCache rightCache key output

/-- Two caches extending warm chain caches of two tables, with corresponding trees. -/
def KeygenRunRelation (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftWarm rightWarm leftCache rightCache : QueryCache HashSpec) : Prop :=
  leftWarm ≤ leftCache ∧ rightWarm ≤ rightCache ∧
    GlobalTreeCacheCorrespondence parameter
      (keyOneTimePublicKey leftWarm parameter leftStart)
      (keyOneTimePublicKey rightWarm parameter rightStart) leftCache rightCache

section Coupling

variable {parameter : PublicParameter} {leftStart rightStart : ChainKey → ChainIndex → Digest}
  {leftWarm rightWarm : QueryCache HashSpec}

/-- Equal outputs and related final caches. -/
def KeygenRunResult (parameter : PublicParameter)
    (leftStart rightStart : ChainKey → ChainIndex → Digest)
    (leftWarm rightWarm : QueryCache HashSpec) {α : Type}
    (left right : α × QueryCache HashSpec) : Prop :=
  left.1 = right.1 ∧
    KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm left.2 right.2

theorem relTriple_randomOracle_retained
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache)
    (input : HashInput) (hinput : MerkleHashInput parameter input) :
    RelTriple ((randomOracle input).run leftCache) ((randomOracle input).run rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  obtain ⟨hleftLe, hrightLe, hcorr⟩ := hrel
  cases hleft : leftCache input with
  | none =>
      have hright : rightCache input = none := by
        rw [← hcorr.merkle input hinput]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_none _ hleft,
        QueryImpl.withCaching_run_none _ hright,
        map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      apply relTriple_bind (relTriple_refl ($ᵗ HashOutput))
      intro leftOutput rightOutput houtput
      subst rightOutput
      apply relTriple_pure_pure
      exact ⟨rfl, hleftLe.trans (QueryCache.le_cacheQuery _ hleft),
        hrightLe.trans (QueryCache.le_cacheQuery _ hright),
        hcorr.cacheQuery_retained input hinput leftOutput⟩
  | some output =>
      have hright : rightCache input = some output := by
        rw [← hcorr.merkle input hinput]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
        QueryImpl.withCaching_run_some _ hright]
      exact relTriple_pure_pure ⟨rfl, hleftLe, hrightLe, hcorr⟩

/-- `relTriple_randomOracle_leafPair` over any endpoints. The proof compares the two queries' result
types, the left and right inputs' `Range`s; over the warm caches' one-time public keys the kernel
would evaluate both inputs to do so. -/
theorem relTriple_randomOracle_leafPair_of
    {leftEndpoints rightEndpoints : ChainKey → ChainIndex → Digest}
    {leftCache rightCache : QueryCache HashSpec} (hleftLe : leftWarm ≤ leftCache)
    (hrightLe : rightWarm ≤ rightCache)
    (hcorr : GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints leftCache
      rightCache) (key : ChainKey) :
    RelTriple
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key))).run
        leftCache)
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key (rightEndpoints key))).run
        rightCache)
      (fun left right => left.1 = right.1 ∧ leftWarm ≤ left.2 ∧ rightWarm ≤ right.2 ∧
        GlobalTreeCacheCorrespondence parameter leftEndpoints rightEndpoints left.2 right.2) := by
  have hlookup := hcorr.leaves key
  unfold hashCacheLookup at hlookup
  cases hleft : leftCache (Concrete.CacheView.keyLeafInput parameter key (leftEndpoints key)) with
  | none =>
      have hright : rightCache (Concrete.CacheView.keyLeafInput parameter key
          (rightEndpoints key)) = none := by
        rw [← hlookup]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_none _ hleft,
        QueryImpl.withCaching_run_none _ hright,
        map_eq_bind_pure_comp, map_eq_bind_pure_comp]
      apply relTriple_bind (relTriple_refl ($ᵗ HashOutput))
      intro leftOutput rightOutput houtput
      subst rightOutput
      apply relTriple_pure_pure
      exact ⟨rfl, hleftLe.trans (QueryCache.le_cacheQuery _ hleft),
        hrightLe.trans (QueryCache.le_cacheQuery _ hright),
        hcorr.cacheQuery_leafPair key leftOutput⟩
  | some output =>
      have hright : rightCache (Concrete.CacheView.keyLeafInput parameter key
          (rightEndpoints key)) = some output := by
        rw [← hlookup]
        exact hleft
      rw [randomOracle, QueryImpl.withCaching_run_some _ hleft,
        QueryImpl.withCaching_run_some _ hright]
      exact relTriple_pure_pure ⟨rfl, hleftLe, hrightLe, hcorr⟩

theorem relTriple_randomOracle_leafPair
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) (key : ChainKey) :
    RelTriple
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey leftWarm parameter leftStart key))).run leftCache)
      ((randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey rightWarm parameter rightStart key))).run rightCache)
      (KeygenRunResult (α := HashOutput) parameter leftStart rightStart leftWarm rightWarm) :=
  relTriple_randomOracle_leafPair_of hrel.1 hrel.2.1 hrel.2.2 key

theorem Concrete.simulateQ_tweakableHash_run (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) (cache : QueryCache HashSpec) :
    (simulateQ randomOracle
      (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest)).run cache =
      (fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
        (randomOracle (tweakableHashInput parameter domain payload)).run cache := by
  simp only [Concrete.tweakableHash, Concrete.oracleHash,
    HasQuery.instOfMonadLift_query, bind_pure_comp, simulateQ_map, StateT.run_map, simulateQ_spec_query]

theorem relTriple_tweakableHash_retained
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache)
    (domain : HashDomain) (hdomain : domain.Retained) (payload : HashInput) :
    RelTriple
      ((simulateQ randomOracle (Concrete.tweakableHash parameter domain payload :
        OracleComp HashSpec Digest)).run leftCache)
      ((simulateQ randomOracle (Concrete.tweakableHash parameter domain payload :
        OracleComp HashSpec Digest)).run rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  rw [Concrete.simulateQ_tweakableHash_run, Concrete.simulateQ_tweakableHash_run]
  change RelTriple
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (tweakableHashInput parameter domain payload)).run leftCache)
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (tweakableHashInput parameter domain payload)).run rightCache) _
  apply relTriple_map
  apply relTriple_post_mono (relTriple_randomOracle_retained hrel _
    ⟨domain, hdomain, (atHashAddress_tweakableHashInput_iff parameter _ _ _).2 rfl⟩)
  intro left right hresult
  exact ⟨congrArg truncateHash hresult.1, hresult.2⟩

theorem relTriple_keyLeafHash
    {leftCache rightCache : QueryCache HashSpec}
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) (key : ChainKey) :
    RelTriple
      ((simulateQ randomOracle (Concrete.tweakableHash parameter key.leafDomain
        (Concrete.leafPayload (keyOneTimePublicKey leftWarm parameter leftStart key)) :
          OracleComp HashSpec Digest)).run leftCache)
      ((simulateQ randomOracle (Concrete.tweakableHash parameter key.leafDomain
        (Concrete.leafPayload (keyOneTimePublicKey rightWarm parameter rightStart key)) :
          OracleComp HashSpec Digest)).run rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  rw [Concrete.simulateQ_tweakableHash_run, Concrete.simulateQ_tweakableHash_run]
  change RelTriple
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey leftWarm parameter leftStart key))).run leftCache)
    ((fun result : HashOutput × QueryCache HashSpec => (truncateHash result.1, result.2)) <$>
      (randomOracle (Concrete.CacheView.keyLeafInput parameter key
        (keyOneTimePublicKey rightWarm parameter rightStart key))).run rightCache) _
  apply relTriple_map
  apply relTriple_post_mono (relTriple_randomOracle_leafPair hrel key)
  intro left right hresult
  exact ⟨congrArg truncateHash hresult.1, hresult.2⟩

variable (hleftWarm : ChainsWarm parameter leftStart leftWarm)
  (hrightWarm : ChainsWarm parameter rightStart rightWarm)
include hleftWarm hrightWarm

theorem relTriple_treeNode_run :
    ∀ (levels : Nat) (node : MerkleNode) (leftCache rightCache : QueryCache HashSpec),
      KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm leftCache rightCache →
      RelTriple
        ((simulateQ randomOracle
          (Concrete.treeNode parameter (fun leafIndex => leftStart (.inl leafIndex)) levels node :
            OracleComp HashSpec Digest)).run leftCache)
        ((simulateQ randomOracle
          (Concrete.treeNode parameter (fun leafIndex => rightStart (.inl leafIndex)) levels node :
            OracleComp HashSpec Digest)).run rightCache)
        (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  intro levels
  induction levels with
  | zero =>
      intro node leftCache rightCache hrel
      rw [Concrete.treeNode_zero_eq, Concrete.treeNode_zero_eq, Concrete.leafAt,
        Concrete.leafAt, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
        hleftWarm.oneTimePublicKey_run_eq hrel.1 node,
        hrightWarm.oneTimePublicKey_run_eq hrel.2.1 node, pure_bind, pure_bind]
      exact relTriple_keyLeafHash hrel (.inl node)
  | succ levels ih =>
      intro node leftCache rightCache hrel
      rw [Concrete.treeNode_succ_eq, Concrete.treeNode_succ_eq, simulateQ_bind,
        StateT.run_bind, simulateQ_bind, StateT.run_bind]
      apply relTriple_bind (ih _ leftCache rightCache hrel)
      intro leftChild rightChild hchild
      obtain ⟨hchildEq, hchildRel⟩ := hchild
      rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, hchildEq]
      apply relTriple_bind (ih _ leftChild.2 rightChild.2 hchildRel)
      intro leftOther rightOther hother
      obtain ⟨hotherEq, hotherRel⟩ := hother
      rw [hotherEq]
      split
      · exact relTriple_tweakableHash_retained hotherRel (.merkle _ node) trivial _
      · exact relTriple_pure_pure ⟨rfl, hotherRel⟩

theorem relTriple_topTreeNode_run :
    ∀ (levels : Nat) (node : TopNode) (leftCache rightCache : QueryCache HashSpec),
      KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm leftCache rightCache →
      RelTriple
        ((simulateQ randomOracle
          (Concrete.topTreeNode parameter (fun key => leftStart (.inr key)) levels node :
            OracleComp HashSpec Digest)).run leftCache)
        ((simulateQ randomOracle
          (Concrete.topTreeNode parameter (fun key => rightStart (.inr key)) levels node :
            OracleComp HashSpec Digest)).run rightCache)
        (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  intro levels
  induction levels with
  | zero =>
      intro node leftCache rightCache hrel
      rw [Concrete.topTreeNode, Concrete.topTreeNode, Concrete.topLeafAt,
        Concrete.topLeafAt, simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind,
        hleftWarm.topOneTimePublicKey_run_eq hrel.1 node,
        hrightWarm.topOneTimePublicKey_run_eq hrel.2.1 node, pure_bind, pure_bind]
      exact relTriple_keyLeafHash hrel (.inr node)
  | succ levels ih =>
      intro node leftCache rightCache hrel
      rw [Concrete.topTreeNode, Concrete.topTreeNode, simulateQ_bind,
        StateT.run_bind, simulateQ_bind, StateT.run_bind]
      apply relTriple_bind (ih _ leftCache rightCache hrel)
      intro leftChild rightChild hchild
      obtain ⟨hchildEq, hchildRel⟩ := hchild
      rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind, hchildEq]
      apply relTriple_bind (ih _ leftChild.2 rightChild.2 hchildRel)
      intro leftOther rightOther hother
      obtain ⟨hotherEq, hotherRel⟩ := hother
      rw [hotherEq]
      split
      · exact relTriple_tweakableHash_retained hotherRel (.topMerkle _ node) trivial _
      · exact relTriple_pure_pure ⟨rfl, hotherRel⟩

omit hleftWarm hrightWarm in
theorem relTriple_topSignFrom_run (key : TopIndex) (root : Digest) (base : Randomness) :
    ∀ (attempts trial : Nat) (leftCache rightCache : QueryCache HashSpec),
      KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm leftCache rightCache →
      RelTriple
        ((simulateQ randomOracle (Concrete.topSignFrom parameter key root base attempts trial :
          OracleComp HashSpec (Option (Randomness × Encoding)))).run leftCache)
        ((simulateQ randomOracle (Concrete.topSignFrom parameter key root base attempts trial :
          OracleComp HashSpec (Option (Randomness × Encoding)))).run rightCache)
        (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  intro attempts
  induction attempts with
  | zero =>
      intro trial leftCache rightCache hrel
      exact relTriple_pure_pure ⟨rfl, hrel⟩
  | succ attempts ih =>
      intro trial leftCache rightCache hrel
      rw [Concrete.topSignFrom, simulateQ_bind, StateT.run_bind]
      apply relTriple_bind (relTriple_tweakableHash_retained hrel (.topEncoding key) trivial _)
      rintro ⟨leftValue, leftDigestCache⟩ ⟨rightValue, rightDigestCache⟩ ⟨hdigestEq, hdigestRel⟩
      dsimp only at hdigestEq hdigestRel ⊢
      subst hdigestEq
      cases TargetSum.decodeDigest leftValue with
      | some encoding =>
          simp only [simulateQ_pure, StateT.run_pure]
          exact relTriple_pure_pure ⟨rfl, hdigestRel⟩
      | none => exact ih _ _ _ hdigestRel

omit hleftWarm hrightWarm in
theorem relTriple_sequenceFin_run {β : Type} :
    ∀ {n : Nat} (leftComputation rightComputation : Fin n → OracleComp HashSpec β),
      (∀ index leftCache rightCache,
        KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm leftCache rightCache →
        RelTriple ((simulateQ randomOracle (leftComputation index)).run leftCache)
          ((simulateQ randomOracle (rightComputation index)).run rightCache)
          (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm)) →
      ∀ leftCache rightCache,
        KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm leftCache rightCache →
        RelTriple
          ((simulateQ randomOracle (Concrete.sequenceFin leftComputation)).run leftCache)
          ((simulateQ randomOracle (Concrete.sequenceFin rightComputation)).run rightCache)
          (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  intro n
  induction n with
  | zero =>
      intro leftComputation rightComputation _ leftCache rightCache hrel
      exact relTriple_pure_pure ⟨rfl, hrel⟩
  | succ n ih =>
      intro leftComputation rightComputation hcomponent leftCache rightCache hrel
      rw [Concrete.sequenceFin, Concrete.sequenceFin, simulateQ_bind, StateT.run_bind,
        simulateQ_bind, StateT.run_bind]
      apply relTriple_bind (hcomponent 0 leftCache rightCache hrel)
      intro leftHead rightHead hhead
      obtain ⟨hheadEq, hheadRel⟩ := hhead
      rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
      apply relTriple_bind (ih (fun index => leftComputation index.succ)
        (fun index => rightComputation index.succ)
        (fun index => hcomponent index.succ) _ _ hheadRel)
      intro leftTail rightTail htail
      obtain ⟨htailEq, htailRel⟩ := htail
      rw [hheadEq, htailEq]
      exact relTriple_pure_pure ⟨rfl, htailRel⟩

/-- Key generation from two warm chain caches couples with equal outputs. -/
theorem relTriple_honestKeygenFrom_run (topBase : TopIndex → Randomness)
    (leftCache rightCache : QueryCache HashSpec)
    (hrel : KeygenRunRelation parameter leftStart rightStart leftWarm rightWarm
      leftCache rightCache) :
    RelTriple
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter leftStart topBase)).run
        leftCache)
      ((simulateQ randomOracle (Concrete.honestKeygenFrom parameter rightStart topBase)).run
        rightCache)
      (KeygenRunResult parameter leftStart rightStart leftWarm rightWarm) := by
  unfold Concrete.honestKeygenFrom Concrete.honestKeygen
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  apply relTriple_bind (relTriple_sequenceFin_run _ _ (fun key cL cR hcomponent => by
    rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
    apply relTriple_bind (relTriple_treeNode_run hleftWarm hrightWarm treeHeight
      (Concrete.bottomRootNode key) cL cR hcomponent)
    intro leftRoot rightRoot hroot
    obtain ⟨hrootEq, hrootRel⟩ := hroot
    rw [hrootEq]
    exact relTriple_topSignFrom_run key rightRoot.1 (topBase key) _ 0 _ _ hrootRel)
    leftCache rightCache hrel)
  intro leftSigned rightSigned hsigned
  obtain ⟨hsignedEq, hsignedRel⟩ := hsigned
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind, StateT.run_bind]
  apply relTriple_bind (relTriple_topTreeNode_run hleftWarm hrightWarm treeHeight
    Concrete.rootNode _ _ hsignedRel)
  intro leftRoot rightRoot hroot
  obtain ⟨hrootEq, hrootRel⟩ := hroot
  rw [hsignedEq, hrootEq]
  exact relTriple_pure_pure ⟨rfl, hrootRel⟩

end Coupling

end XmssSecurity
end

end

-- XmssSecurity/Proof/ChainTableTrajectories.lean
section

@[expose] public section

/-!
# Chain value tables as lists of trajectories

`allChainKeys` lists the chain keys of both layers in a fixed order, and a `FullChainTrajectory`
holds the `chainLength` values of one chain. `listOfChainValueTable` turns a table of chain values
into one trajectory per key and `chainValueTableOfList` reads a table back from such a list, which
`listOfChainValueTable` recovers when it has one trajectory per key
(`listOfChainValueTable_chainValueTableOfList`).
-/

open OracleComp OracleSpec ENNReal

namespace XmssSecurity

abbrev FullChainTrajectory := Vector Digest (chainLength - 1 + 1)

/-- Every one-time key of both layers, in a fixed order. -/
noncomputable def allChainKeys : List ChainKey :=
  Finset.univ.toList

theorem allChainKeys_nodup : allChainKeys.Nodup :=
  Finset.nodup_toList Finset.univ

theorem mem_allChainKeys (key : ChainKey) : key ∈ allChainKeys := by
  simp [allChainKeys]

theorem allChainKeys_length : allChainKeys.length = Fintype.card ChainKey := by
  simp [allChainKeys]

attribute [irreducible] allChainKeys

theorem fullChainTrajectory_length_eq : chainLength - 1 + 1 = chainLength := by
  decide

def FullChainTrajectory.toDigitTable
    (values : FullChainTrajectory) : Digit → Digest := fun digit =>
  values[digit.val]'(by
    have hdigit := digit.isLt
    omega)

def FullChainTrajectory.ofDigitTable
  (values : Digit → Digest) : FullChainTrajectory :=
  Vector.ofFn fun index => values ⟨index.val, by
    have hindex := index.isLt
    simpa only [fullChainTrajectory_length_eq] using hindex⟩

noncomputable def chainKeyPosition (key : ChainKey) : Fin allChainKeys.length :=
  ⟨allChainKeys.idxOf key, List.idxOf_lt_length_iff.mpr (mem_allChainKeys key)⟩

@[simp]
theorem allChainKeys_get_chainKeyPosition (key : ChainKey) :
    allChainKeys.get (chainKeyPosition key) = key :=
  List.idxOf_get (List.idxOf_lt_length_iff.mpr (mem_allChainKeys key))

noncomputable def listOfChainValueTable
    (table : ChainValueIndex → Digest) : List FullChainTrajectory :=
  allChainKeys.map fun key =>
    FullChainTrajectory.ofDigitTable fun digit => table (key, digit)

@[simp]
noncomputable def chainValueTableOfList
    (values : List FullChainTrajectory) : ChainValueIndex → Digest := fun index =>
  if hlength : allChainKeys.length = values.length then
    (values[(chainKeyPosition index.1).val]'(by
      have hposition := (chainKeyPosition index.1).isLt
      omega)).toDigitTable index.2
  else
    0

@[simp]
theorem listOfChainValueTable_chainValueTableOfList
    (values : List FullChainTrajectory) (hlength : values.length = Fintype.card ChainKey) :
    listOfChainValueTable (chainValueTableOfList values) = values := by
  apply List.ext_getElem
  · simp [listOfChainValueTable, allChainKeys_length, hlength]
  · intro index hleft hright
    simp only [listOfChainValueTable, List.getElem_map]
    apply Vector.ext
    intro digit hdigit
    unfold FullChainTrajectory.ofDigitTable chainValueTableOfList
    rw [Vector.getElem_ofFn]
    split
    · rename_i htableLength
      have hindex : index < allChainKeys.length := by
        rw [allChainKeys_length, ← hlength]
        exact hright
      have hposition : (chainKeyPosition allChainKeys[index]).val = index :=
        List.get_idxOf allChainKeys_nodup ⟨index, hindex⟩
      have hvalue :
          values[(chainKeyPosition allChainKeys[index]).val] = values[index] := by
        rw [← Option.some_inj, ← List.getElem?_eq_getElem,
          ← List.getElem?_eq_getElem, hposition]
      dsimp only
      rw [hvalue]
      unfold FullChainTrajectory.toDigitTable
      rfl
    · rename_i htableLength
      exact (htableLength (allChainKeys_length.trans hlength.symm)).elim

end XmssSecurity
end

end
