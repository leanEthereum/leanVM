module

public import LeanSphincs.Proof.Scheme.Domains

@[expose] public section

/-! Finite structural positions and their exact serialized addresses. The position type overapproximates
the retained subtree; pruning selects the positions that are prepared. FORS positions are the leaves and
nodes of every tree of every instance and the instance's `T_k`, whose label is the FORS key. -/

namespace leanSphincs

variable [Params]

/-- The fields of an address fit their serialized words (32 bits for a tree node's level and index). -/
def HashDomain.InRange : HashDomain → Prop
  | .node _ _ level nodeIdx => level < 2 ^ 32 ∧ nodeIdx < 2 ^ 32
  | .forsNode _ _ level nd => nd.val < 2 ^ (forsHeight - (level.val + 1))
  | _ => True

namespace Security

abbrev ForsSecrets := Index → FTree → FLeaf → Digest

private theorem fin_of_ofNat_eq {w n : Nat} {a b : Fin n} (hn : n ≤ 2 ^ w)
    (h : BitVec.ofNat w a.val = BitVec.ofNat w b.val) : a = b :=
  Fin.ext (ofNat_inj_of_lt (a.isLt.trans_le hn) (b.isLt.trans_le hn) h)

theorem hashFields_injective {left right : HashDomain} (hl : HashDomain.InRange left)
    (hr : HashDomain.InRange right) (heq : hashDomainFields left = hashDomainFields right) : left = right := by
  cases left <;> cases right
  case forsLeaf.forsNode => exact (forsLeaf_ne_forsNode _ _ _ _ _ _ _ heq).elim
  case forsNode.forsLeaf => exact (forsLeaf_ne_forsNode _ _ _ _ _ _ _ heq.symm).elim
  all_goals simp only [hashDomainFields] at heq
  all_goals try
    have htype := congrArg TweakFields.type heq
    simp [instanceFields, treeFields] at htype
    done
  case chain.chain =>
    obtain ⟨rfl, rfl, hleaf, hchain, hstep⟩ := treeFields_inj heq
    cases leaf_ofNat_injective hleaf
    cases fin_of_ofNat_eq (numChains_le.trans (by decide)) hchain
    cases fin_of_ofNat_eq ((Nat.sub_le _ _).trans (chainLength_le.trans (by decide))) hstep
    rfl
  case leaf.leaf | encoding.encoding =>
    obtain ⟨rfl, rfl, hleaf, -, -⟩ := treeFields_inj heq
    cases leaf_ofNat_injective hleaf
    rfl
  case node.node =>
    obtain ⟨rfl, rfl, -, hlevel, hindex⟩ := treeFields_inj heq
    cases ofNat_inj_of_lt hl.1 hr.1 hlevel
    cases ofNat_inj_of_lt hl.2 hr.2 hindex
    rfl
  case forsLeaf.forsLeaf leaf _ _ leaf' =>
    obtain ⟨rfl, -, hword3⟩ := instanceFields_inj heq
    obtain ⟨rfl, hleaf⟩ := forsTreeIndex_ofNat_injective leaf.isLt leaf'.isLt hword3
    cases Fin.ext hleaf
    rfl
  case forsNode.forsNode level _ _ _ level' _ =>
    obtain ⟨rfl, hword2, hword3⟩ := instanceFields_inj heq
    have := level.isLt; have := level'.isLt; have := Params.forsHeight_le
    have := ofNat_inj_of_lt (w := 32) (by omega) (by omega) hword2
    cases Fin.ext (show level.val = level'.val by omega)
    obtain ⟨rfl, hnode⟩ := forsTreeIndex_ofNat_injective hl hr hword3
    cases Fin.ext hnode
    rfl
  case forsRoots.forsRoots =>
    obtain ⟨rfl, -, -⟩ := instanceFields_inj heq
    rfl

theorem fors_child_lt_capacity {level node : Nat} (hlevel : level + 1 ≤ forsHeight)
    (hindex : node < 2 ^ (forsHeight - (level + 1))) : 2 * node + 1 < 2 ^ forsHeight :=
  (child_index_bound hlevel hindex).trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem fnode_child_lt {level : FLevel} (nd : Fin (2 ^ (forsHeight - (level.val + 1))))
    (hlevel : 0 < level.val) : 2 * nd.val + 1 < 2 ^ (forsHeight - (level.val - 1 + 1)) := by
  rw [Nat.sub_add_cancel hlevel]
  exact child_index_bound level.isLt nd.isLt

/-- A structural position of the honest key. A `node` (`fnode`) at `level` is the node of actual level
`level + 1` over the `leaf` (`fleaf`) positions; `froots` is `T_k` of an instance. -/
inductive Position where
  | chain (lay : Layer) (tree : TreeIndex) (leafIdx : LeafIndex) (chainIdx : ChainIndex)
      (step : ChainStep)
  | leaf (lay : Layer) (tree : TreeIndex) (leafIdx : LeafIndex)
  | node (lay : Layer) (tree : TreeIndex) (level : Fin maxLayerHeight) (nodeIdx : LeafIndex)
  | fleaf (index : Index) (κ : FTree) (leaf : FLeaf)
  | fnode (index : Index) (κ : FTree) (level : FLevel) (node : Fin (2 ^ (forsHeight - (level.val + 1))))
  | froots (index : Index)
  deriving DecidableEq

instance positionFintype : Fintype Position where
  elems :=
    (Finset.univ.image fun x : Layer × TreeIndex × LeafIndex × ChainIndex × ChainStep =>
      Position.chain x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) ∪
    (Finset.univ.image fun x : Layer × TreeIndex × LeafIndex => Position.leaf x.1 x.2.1 x.2.2) ∪
    (Finset.univ.image fun x : Layer × TreeIndex × Fin maxLayerHeight × LeafIndex =>
      Position.node x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
    (Finset.univ.image fun x : Index × FTree × FLeaf => Position.fleaf x.1 x.2.1 x.2.2) ∪
    (Finset.univ.image fun x : Index × FTree × (Σ level : FLevel, Fin (2 ^ (forsHeight - (level.val + 1)))) =>
      Position.fnode x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
    (Finset.univ.image fun index : Index => Position.froots index)
  complete := by
    intro p
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    cases p with
    | chain lay tree leafIdx chainIdx step =>
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(lay, tree, leafIdx, chainIdx, step), rfl⟩))))
    | leaf lay tree leafIdx => exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(lay, tree, leafIdx), rfl⟩))))
    | node lay tree level nodeIdx => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(lay, tree, level, nodeIdx), rfl⟩)))
    | fleaf index κ leaf => exact Or.inl (Or.inl (Or.inr ⟨(index, κ, leaf), rfl⟩))
    | fnode index κ level node => exact Or.inl (Or.inr ⟨(index, κ, ⟨level, node⟩), rfl⟩)
    | froots index => exact Or.inr ⟨index, rfl⟩

namespace Position

def domain : Position → HashDomain
  | .chain lay tree leafIdx chainIdx step => HashDomain.chain lay tree leafIdx chainIdx step
  | .leaf lay tree leafIdx => HashDomain.leaf lay tree leafIdx
  | .node lay tree level nodeIdx => HashDomain.node lay tree (level.val + 1) nodeIdx.val
  | .fleaf index κ lf => HashDomain.forsLeaf index κ lf
  | .fnode index κ level nd =>
      HashDomain.forsNode index κ level ⟨nd.val, nd.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩
  | .froots index => HashDomain.forsRoots index

theorem domain_inRange (p : Position) : HashDomain.InRange p.domain := by
  cases p with
  | node lay tree level nodeIdx =>
      have hlevel := level.isLt
      have hmax := maxLayerHeight_le
      have hh := totalHeight_le_34
      show level.val + 1 < 2 ^ 32 ∧ nodeIdx.val < 2 ^ 32
      exact ⟨by omega, leaf_lt_two_pow_32 nodeIdx⟩
  | fnode index κ level nd => exact nd.isLt
  | _ => exact (trivial : True)

theorem domain_injective {p q : Position} (h : p.domain = q.domain) : p = q := by
  cases p <;> cases q <;> simp only [domain, reduceCtorEq] at h
  case fnode.fnode =>
    simp only [HashDomain.forsNode.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, hnd⟩ := h
    cases Fin.ext hnd
    rfl
  all_goals simp_all [Fin.ext_iff]

/-- The last chain step, the one whose answer is the chain's endpoint. -/
def lastChainStep : ChainStep := ⟨chainLength - 2, by have := two_le_chainLength; omega⟩

def froot (index : Index) (κ : FTree) : Position :=
  .fnode index κ Concrete.rootLevel ⟨0, Nat.two_pow_pos _⟩

/-- The positions whose values the payload at this one is built from. -/
def children : Position → List Position
  | .chain lay tree leafIdx chainIdx step =>
      if h : 0 < step.val then [.chain lay tree leafIdx chainIdx ⟨step.val - 1, by omega⟩] else []
  | .leaf lay tree leafIdx =>
      List.ofFn fun chainIdx : ChainIndex => .chain lay tree leafIdx chainIdx lastChainStep
  | .node lay tree level nodeIdx =>
      if hidx : 2 * nodeIdx.val + 1 < 2 ^ maxLayerHeight then
        if hlevel : 0 < level.val then
          [.node lay tree ⟨level.val - 1, by omega⟩ ⟨2 * nodeIdx.val, by omega⟩,
            .node lay tree ⟨level.val - 1, by omega⟩ ⟨2 * nodeIdx.val + 1, by omega⟩]
        else
          [.leaf lay tree ⟨2 * nodeIdx.val, by omega⟩,
            .leaf lay tree ⟨2 * nodeIdx.val + 1, by omega⟩]
      else []
  | .fleaf _ _ _ => []
  | .fnode index κ level nd =>
      if hlevel : 0 < level.val then
        [.fnode index κ ⟨level.val - 1, by omega⟩ ⟨2 * nd.val, Nat.lt_of_succ_lt (fnode_child_lt nd hlevel)⟩,
          .fnode index κ ⟨level.val - 1, by omega⟩ ⟨2 * nd.val + 1, fnode_child_lt nd hlevel⟩]
      else
        [.fleaf index κ ⟨2 * nd.val, Nat.lt_of_succ_lt (fors_child_lt_capacity level.isLt nd.isLt)⟩,
          .fleaf index κ ⟨2 * nd.val + 1, fors_child_lt_capacity level.isLt nd.isLt⟩]
  | .froots index => List.ofFn fun κ : FTree => froot index κ

/-- A measure the payload recursion descends: a position's children are strictly below it. -/
def depth : Position → Nat
  | .chain _ _ _ _ step => step.val
  | .leaf _ _ _ => chainLength
  | .node _ _ level _ => chainLength + 1 + level.val
  | .fleaf _ _ _ => 0
  | .fnode _ _ level _ => 1 + level.val
  | .froots _ => 1 + forsHeight

theorem depth_lt_of_mem_children {c d : Position} (hmem : c ∈ d.children) :
    c.depth < d.depth := by
  cases d with
  | chain lay tree leafIdx chainIdx step =>
      rw [children] at hmem
      split at hmem
      · rw [List.mem_singleton] at hmem
        subst hmem
        simp only [depth]
        omega
      · simp at hmem
  | leaf =>
      simp only [children, List.mem_ofFn] at hmem
      obtain ⟨chainIdx, hmem⟩ := hmem
      subst hmem
      have := two_le_chainLength
      simp only [depth, lastChainStep]
      omega
  | node lay tree level nodeIdx =>
      rw [children] at hmem
      split at hmem
      · split at hmem <;> rcases List.mem_pair.mp hmem with h | h <;> subst h <;>
          simp only [depth] <;> omega
      · simp at hmem
  | fleaf => simp [children] at hmem
  | fnode index κ level nd =>
      rw [children] at hmem
      split at hmem <;> rcases List.mem_pair.mp hmem with h | h <;> subst h <;>
        simp only [depth] <;> omega
  | froots index =>
      simp only [children, List.mem_ofFn] at hmem
      obtain ⟨κ, rfl⟩ := hmem
      have := Params.forsHeight_ge
      simp only [froot, depth, Concrete.rootLevel]
      omega

theorem fields_injective {left right : Position}
    (h : hashDomainFields left.domain = hashDomainFields right.domain) : left = right :=
  domain_injective (hashFields_injective left.domain_inRange right.domain_inRange h)

theorem input_separated (parameter : PublicParameter) {left right : Position}
    (hne : left ≠ right) (leftPayload rightPayload : HashInput) :
    tweakableHashInput parameter left.domain leftPayload ≠
      tweakableHashInput parameter right.domain rightPayload := by
  intro h
  exact hne (fields_injective (tweakableInput_injective h).1)

end Position

end Security
end leanSphincs
