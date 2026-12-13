module

public import LeanSphincs.Proof.Scheme.Recovery
public import LeanSphincs.Proof.Seed.Slots

@[expose] public section

/-! Correctness of the pruned Merkle path at every layer: the top layer's kept subtree and its
surrogates (the parts of one SHAKE256 answer, `surrogateTable`), and the whole trees below it. -/

open OracleComp

namespace leanSphincs.Completeness

variable [Params]

open Concrete Seeded

variable (f : QueryImpl HashSpec Id)

/-! ### The shape of the layers -/

theorem layerHeight_top : layerHeight topLayer = maxLayerHeight := ite_eq_left rfl

theorem layerHeight_of_ne_top (lay : Layer) (h : lay.val ≠ 0) : layerHeight lay = lowerHeight :=
  ite_eq_right h

theorem heightBelow_top : heightBelow topLayer = lowerHeight * (numLayers - 1) := by
  simp [heightBelow, topLayer]

theorem maxLayerHeight_add : heightBelow topLayer + maxLayerHeight = totalHeight := by
  rw [heightBelow_top]
  have h1 := Params.lower_le
  have h2 := numLayers_pos
  unfold maxLayerHeight
  have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

theorem heightBelow_le_subtree : heightBelow topLayer ≤ subtreeHeight := by
  rw [heightBelow_top]; exact Params.below_le

theorem keptHeight_top : keptHeight topLayer = subtreeHeight - heightBelow topLayer := ite_eq_left rfl

theorem keptHeight_of_ne_top (lay : Layer) (h : lay.val ≠ 0) : keptHeight lay = layerHeight lay :=
  ite_eq_right h

theorem keptHeight_le (lay : Layer) : keptHeight lay ≤ layerHeight lay := by
  by_cases h : lay.val = 0
  · have hl : lay = topLayer := Fin.ext h
    subst hl
    rw [keptHeight_top, layerHeight_top]
    have := maxLayerHeight_add
    have := subtreeHeight_le_total
    omega
  · rw [keptHeight_of_ne_top lay h]

theorem kept_of_ne_top (lay : Layer) (h : lay.val ≠ 0)
    (leaf : LeafIndex) (hleaf : leaf.val < 2 ^ layerHeight lay) : Kept lay leaf := by
  unfold Kept
  rw [keptHeight_of_ne_top lay h, Nat.div_eq_of_lt hleaf]

theorem leafIndexAt_lt (index : Index) (lay : Layer) :
    (leafIndexAt index lay).val < 2 ^ layerHeight lay :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem leafIndexAt_top (index : Index) :
    (leafIndexAt index topLayer).val = index.val / 2 ^ heightBelow topLayer := by
  unfold leafIndexAt
  simp only
  rw [layerHeight_top]
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.add_comm, maxLayerHeight_add]
  exact index.isLt

/-- The key of a layer on the path of an index signs the index's bits above that layer: its tree
`index / 2^heightBelow lay` of the layer below, or the instance itself at the bottom. -/
theorem childTree_path (index : Index) (lay : Layer) :
    (childTree lay (treeIndexAt index lay) (leafIndexAt index lay)).val =
      index.val / 2 ^ heightBelow lay := by
  simp only [childTree, treeIndexAt, leafIndexAt]
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.div_add_mod']
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) index.isLt)

theorem heightBelow_succ (lay : Layer) (hbelow : lay.val + 1 < numLayers) :
    heightBelow ⟨lay.val + 1, hbelow⟩ + layerHeight ⟨lay.val + 1, hbelow⟩ = heightBelow lay := by
  rw [layerHeight_of_ne_top _ (Nat.succ_ne_zero _)]
  simp only [heightBelow]
  have : numLayers - 1 - lay.val = (numLayers - 1 - (lay.val + 1)) + 1 := by omega
  rw [this, Nat.mul_succ]

theorem childTree_path_above (index : Index) (lay : Layer) (hbelow : lay.val + 1 < numLayers) :
    childTree lay (treeIndexAt index lay) (leafIndexAt index lay) =
      treeIndexAt index ⟨lay.val + 1, hbelow⟩ := by
  apply Fin.ext
  rw [childTree_path]
  simp only [treeIndexAt]
  rw [heightBelow_succ lay hbelow]

theorem childTree_path_bottom (index : Index) :
    childTree bottomLayer (treeIndexAt index bottomLayer) (leafIndexAt index bottomLayer) = index := by
  apply Fin.ext
  rw [childTree_path]
  simp [heightBelow, bottomLayer]

theorem kept_leafIndexAt (index : Index) (hland : Landed index)
    (lay : Layer) : Kept lay (leafIndexAt index lay) := by
  by_cases h : lay.val = 0
  · have hl : lay = topLayer := Fin.ext h
    subst hl
    unfold Kept
    rw [leafIndexAt_top, keptHeight_top, Nat.div_div_eq_div_mul, ← pow_add,
      Nat.add_sub_cancel' heightBelow_le_subtree]
    exact hland
  · exact kept_of_ne_top lay h _ (leafIndexAt_lt index lay)

theorem landed_of_kept_top (index : Index)
    (hkept : Kept topLayer (leafIndexAt index topLayer)) : Landed index := by
  unfold Kept at hkept
  rw [leafIndexAt_top, keptHeight_top, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.add_sub_cancel' heightBelow_le_subtree] at hkept
  exact hkept

/-! ### The path -/

variable [ShakeTable]

/-- The surrogate sibling at a level of the top layer above its kept part: part `level - b` of the
SHAKE256 answer at the surrogates' input (`surrogateSlot`). -/
def surrogateValue (parameter : PublicParameter) (seed : MasterSeed) (level : Nat) : Digest :=
  secretOf (surrogateSlot level) (ShakeTable.fn (keygenHashInput parameter .surrogates seed))

/-- The surrogate siblings of a layer by level: the parts of the SHAKE256 answer at the surrogates'
input for a pruned layer, zero for a whole one. -/
def surrogateTable (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) : Nat → Digest :=
  evalWithAnswerFn f (surrogates parameter seed lay : OracleComp HashSpec (Nat → Digest))

theorem surrogateTable_of_lt (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    (h : keptHeight lay < layerHeight lay) :
    surrogateTable f parameter seed lay = fun level =>
      secretOf (level - keptHeight lay) (shakePrefix .surrogates
        (ShakeTable.fn (keygenHashInput parameter .surrogates seed))) := by
  simp only [surrogateTable, surrogates, ite_eq_left h, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_deriveSecrets]

theorem surrogateTable_apply (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer)
    {level : Nat} (hlow : keptHeight lay ≤ level) (hhigh : level < layerHeight lay) :
    surrogateTable f parameter seed lay level = surrogateValue parameter seed level := by
  have htop : lay = topLayer := by
    by_contra hne
    have := keptHeight_of_ne_top lay (fun h0 => hne (Fin.ext h0))
    omega
  subst htop
  have hlt : level < maxLayerHeight := lt_of_lt_of_le hhigh (layerHeight_le topLayer)
  have hsub := maxLayerHeight_sub_keptHeight
  rw [surrogateTable_of_lt f parameter seed topLayer (by omega), surrogateValue,
    surrogateSlot_of_le hlow hlt]
  exact secretOf_shakePrefix_surrogates _ (by rw [← hsub, ← layerHeight_top]; omega)

theorem eval_treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (level : Fin (layerHeight lay)) :
    evalWithAnswerFn f (Seeded.treePath parameter lay tree seed leaf
        : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) level
      = if level.val < keptHeight lay then
          node f parameter lay tree seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
        else surrogateTable f parameter seed lay level.val := by
  simp only [Seeded.treePath, evalWithAnswerFn_bind, eval_sequenceFin]
  split <;> rfl

omit [ShakeTable] in
theorem kept_div (lay : Layer) (leaf : LeafIndex)
    (hkept : Kept lay leaf) (steps : Nat) :
    leaf.val / 2 ^ (keptHeight lay + steps) = 0 / 2 ^ steps := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, hkept]

/-- The kept part's path followed by the surrogate siblings recovers every node of the spine. -/
theorem eval_treeFold_spine (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (hkept : Kept lay leaf)
    (path : Nat → Digest) (sibling : Nat → Digest)
    (hlow : ∀ level, level < keptHeight lay →
      path level = node f parameter lay tree seed level (Nat.xor (leaf.val / 2 ^ level) 1))
    (steps : Nat)
    (hhigh : ∀ t, t < steps → path (keptHeight lay + t) = sibling (keptHeight lay + t)) :
    evalWithAnswerFn f (treeFold parameter lay tree leaf path (keptHeight lay + steps)
      (node f parameter lay tree seed 0 leaf.val) : OracleComp HashSpec Digest) =
    evalWithAnswerFn f (spineNode parameter lay tree sibling
      (node f parameter lay tree seed (keptHeight lay) 0) steps : OracleComp HashSpec Digest) := by
  induction steps with
  | zero =>
      rw [Nat.add_zero, eval_treeFold_path f parameter lay tree seed leaf path _ hlow]
      rw [hkept]
      rfl
  | succ steps ih =>
      rw [Nat.add_succ, treeFold, evalWithAnswerFn_bind,
        ih (fun t ht => hhigh t (Nat.lt_succ_of_lt ht)), hhigh steps (Nat.lt_succ_self _)]
      have hbit : leaf.val.testBit (keptHeight lay + steps) =
          (0 / 2 ^ steps).testBit 0 := by
        rw [← kept_div lay leaf hkept steps]
        simpa only [Nat.zero_add] using Nat.testBit_add leaf.val 0 (keptHeight lay + steps)
      have hidx : leaf.val / 2 ^ (keptHeight lay + steps + 1) =
          0 / 2 ^ steps / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, kept_div lay leaf hkept steps]
      simp only [spineNode, evalWithAnswerFn_bind, hbit, hidx, Nat.zero_div, Nat.zero_testBit,
        Bool.false_eq_true, ↓reduceIte]

omit [ShakeTable] in
theorem spineNode_congr {m : Type → Type} [Monad m] [HasQuery HashSpec m]
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (sibling sibling' : Nat → Digest)
    (keptRoot : Digest) (steps : Nat)
    (h : ∀ t, t < steps → sibling (keptHeight lay + t) = sibling' (keptHeight lay + t)) :
    (spineNode parameter lay tree sibling keptRoot steps : m Digest) =
      spineNode parameter lay tree sibling' keptRoot steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
      rw [spineNode, spineNode, ih (fun t ht => h t (Nat.lt_succ_of_lt ht)),
        h steps (Nat.lt_succ_self _)]

/-- The root of a layer's tree: the spine over the surrogates and the root of the kept part. -/
theorem eval_treeRoot_spine (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) :
    evalWithAnswerFn f (treeRoot parameter lay tree seed : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (spineNode parameter lay tree (surrogateValue parameter seed)
        (node f parameter lay tree seed (keptHeight lay) 0) (layerHeight lay - keptHeight lay)
        : OracleComp HashSpec Digest) := by
  have hb := keptHeight_le lay
  simp only [treeRoot, evalWithAnswerFn_bind]
  rw [spineNode_congr parameter lay tree (evalWithAnswerFn f (surrogates parameter seed lay))
    (surrogateValue parameter seed) _ _ (fun t ht =>
      surrogateTable_apply f parameter seed lay (Nat.le_add_right _ _) (by omega))]
  rfl

/-- A complete pruned authentication path reaches the generated root of the layer's tree. -/
theorem eval_treeFold_pruned_path (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (hkept : Kept lay leaf)
    (path : Nat → Digest)
    (hpath : ∀ level (hlevel : level < layerHeight lay), path level =
      evalWithAnswerFn f (Seeded.treePath parameter lay tree seed leaf
        : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) ⟨level, hlevel⟩) :
    evalWithAnswerFn f (treeFold parameter lay tree leaf path (layerHeight lay)
      (node f parameter lay tree seed 0 leaf.val) : OracleComp HashSpec Digest) =
    evalWithAnswerFn f (treeRoot parameter lay tree seed : OracleComp HashSpec Digest) := by
  have hb := keptHeight_le lay
  have hsum : keptHeight lay + (layerHeight lay - keptHeight lay) = layerHeight lay :=
    Nat.add_sub_of_le hb
  rw [eval_treeRoot_spine]
  conv_lhs => rw [← hsum]
  apply eval_treeFold_spine f parameter lay tree seed leaf hkept path
    (surrogateValue parameter seed)
  · intro level hlevel
    have hlt : level < layerHeight lay := lt_of_lt_of_le hlevel hb
    rw [hpath level hlt, eval_treePath, ite_eq_left hlevel]
  · intro t ht
    have hlt : keptHeight lay + t < layerHeight lay := by omega
    rw [hpath _ hlt, eval_treePath,
      ite_eq_right (show ¬keptHeight lay + t < keptHeight lay by omega),
      surrogateTable_apply f parameter seed lay (Nat.le_add_right _ _) hlt]

/-! ### The kept tree of the key -/

/-- The first component of `treeNodes` is `treeNode`, as programs. -/
theorem treeNodes_fst (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx,
      Prod.fst <$> (Seeded.treeNodes parameter lay tree seed level nodeIdx :
        OracleComp HashSpec (Digest × (Nat → Nat → Digest))) =
      Seeded.treeNode parameter lay tree seed level nodeIdx
  | 0, nodeIdx => by
      simp [Seeded.treeNodes, Seeded.treeNode]
  | level + 1, nodeIdx => by
      rw [Seeded.treeNode, ← treeNodes_fst parameter lay tree seed level (2 * nodeIdx),
        ← treeNodes_fst parameter lay tree seed level (2 * nodeIdx + 1)]
      simp [Seeded.treeNodes]

theorem eval_treeNodes_fst (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (level nodeIdx : Nat) :
    (evalWithAnswerFn f (Seeded.treeNodes parameter lay tree seed level nodeIdx :
      OracleComp HashSpec (Digest × (Nat → Nat → Digest)))).1 =
      node f parameter lay tree seed level nodeIdx := by
  rw [node, ← treeNodes_fst, evalWithAnswerFn_map]

/-- The nodes that `treeNodes` stores are the nodes of the tree. -/
theorem eval_treeNodes_snd (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx z i, z ≤ level → i / 2 ^ (level - z) = nodeIdx →
      (evalWithAnswerFn f (Seeded.treeNodes parameter lay tree seed level nodeIdx :
        OracleComp HashSpec (Digest × (Nat → Nat → Digest)))).2 z i =
        node f parameter lay tree seed z i
  | 0, nodeIdx, z, i, hz, hi => by
      obtain rfl : z = 0 := by omega
      simp only [Nat.sub_zero, pow_zero, Nat.div_one] at hi
      subst hi
      have h := eval_treeNodes_fst f parameter lay tree seed 0 i
      rw [← h]
      simp only [Seeded.treeNodes, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  | level + 1, nodeIdx, z, i, hz, hi => by
      have h := eval_treeNodes_fst f parameter lay tree seed (level + 1) nodeIdx
      simp only [Seeded.treeNodes, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at h ⊢
      by_cases hzl : z = level + 1
      · subst hzl
        simp only [Nat.sub_self, pow_zero, Nat.div_one] at hi
        subst hi
        simpa using h
      · have hz' : z ≤ level := by omega
        have hpow : 2 ^ (level + 1 - z) = 2 ^ (level - z) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [hpow, ← Nat.div_div_eq_div_mul] at hi
        simp only [hzl, ↓reduceIte]
        by_cases hleft : i / 2 ^ (level - z) = 2 * nodeIdx
        · simp only [hleft, ↓reduceIte]
          exact eval_treeNodes_snd parameter lay tree seed level (2 * nodeIdx) z i hz' hleft
        · simp only [hleft, ↓reduceIte]
          exact eval_treeNodes_snd parameter lay tree seed level (2 * nodeIdx + 1) z i hz'
            (by omega)

omit [Params] [ShakeTable] in
theorem xor_one_div (x k : Nat) (hk : 0 < k) (hx : x / 2 ^ k = 0) : Nat.xor x 1 / 2 ^ k = 0 := by
  have hlt : x < 2 ^ k := by
    rcases Nat.lt_or_ge x (2 ^ k) with h | h
    · exact h
    · have := Nat.div_pos h (Nat.two_pow_pos k); omega
  exact Nat.div_eq_of_lt (Nat.xor_lt_two_pow hlt (Nat.one_lt_two_pow (by omega)))

/-- The path read from the kept nodes of the seed is the path `treePath` computes, at a kept leaf. -/
theorem keptPath_eq (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (hkept : Kept lay leaf) :
    keptPath (evalWithAnswerFn f (Seeded.treeNodes parameter lay tree seed (keptHeight lay) 0 :
        OracleComp HashSpec (Digest × (Nat → Nat → Digest)))).2
      (surrogateTable f parameter seed lay) lay leaf =
    evalWithAnswerFn f (Seeded.treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) := by
  funext level
  rw [eval_treePath, keptPath]
  split
  · next hlevel =>
    refine eval_treeNodes_snd f parameter lay tree seed _ 0 _ _ hlevel.le ?_
    apply xor_one_div _ _ (by omega)
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    have : level.val + (keptHeight lay - level.val) = keptHeight lay := by omega
    rw [this]
    exact hkept
  · rfl

/-- The kept nodes and the surrogates of a key give every kept leaf of the top tree the path that
`treePath` computes from its seed under `f`. -/
def KeptCorrect (secretKey : Seeded.SecretKey) : Prop :=
  ∀ leaf : LeafIndex, Kept topLayer leaf →
    keptPath secretKey.kept secretKey.surrogates topLayer leaf =
      evalWithAnswerFn f (Seeded.treePath secretKey.parameter topLayer rootTree secretKey.seed leaf :
        OracleComp HashSpec (Fin (layerHeight topLayer) → Digest))

/-- The secret key of a seed, a parameter, a root and `SK.prf` that holds the kept nodes and the
surrogates of the seed under `f`: the key that key generation returns. -/
abbrev honestKey (seed : MasterSeed) (parameter : PublicParameter) (root : Digest)
    (prf : HashOutput) : Seeded.SecretKey :=
  ⟨seed, parameter, root, prf,
    (evalWithAnswerFn f (Seeded.treeNodes parameter topLayer rootTree seed (keptHeight topLayer) 0 :
      OracleComp HashSpec (Digest × (Nat → Nat → Digest)))).2,
    surrogateTable f parameter seed topLayer⟩

theorem keptCorrect_honestKey (seed : MasterSeed) (parameter : PublicParameter) (root : Digest)
    (prf : HashOutput) : KeptCorrect f (honestKey f seed parameter root prf) :=
  fun leaf hkept => keptPath_eq f parameter topLayer rootTree seed leaf hkept

/-- Key generation under `f` returns the root of the top tree and the honest key of the seed. -/
theorem eval_keygenFromSeed_honestKey (seed : MasterSeed) (keys : ShakeOutput)
    (hkeys : evalWithAnswerFn f (deriveKeys seed : OracleComp HashSpec ShakeOutput) = keys)
    (root : Digest)
    (hroot : evalWithAnswerFn f (Seeded.treeRoot (keyParameter keys) topLayer rootTree seed :
      OracleComp HashSpec Digest) = root) :
    evalWithAnswerFn f (Seeded.keygenFromSeed seed : OracleComp HashSpec (PublicKey × Seeded.SecretKey)) =
      (⟨root, keyParameter keys⟩, honestKey f seed (keyParameter keys) root (keyPrf keys)) := by
  subst hkeys hroot
  simp only [Seeded.keygenFromSeed, Seeded.treeRoot, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_treeNodes_fst]
  rfl

omit [ShakeTable] in
theorem treeIndexAt_top (index : Index) : treeIndexAt index topLayer = rootTree := by
  apply Fin.ext
  change index.val / 2 ^ (heightBelow topLayer + layerHeight topLayer) = 0
  rw [layerHeight_top, maxLayerHeight_add]
  exact Nat.div_eq_of_lt index.isLt

/-- Under a key with correct kept nodes, the path the signer attaches at a kept instance is the one
`treePath` computes. -/
theorem eval_layerPath (secretKey : Seeded.SecretKey) (hkept : KeptCorrect f secretKey)
    (index : Index) (hland : Landed index) (lay : Layer) :
    evalWithAnswerFn f (Seeded.layerPath secretKey lay (treeIndexAt index lay)
        (leafIndexAt index lay) : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) =
      evalWithAnswerFn f (Seeded.treePath secretKey.parameter lay (treeIndexAt index lay)
        secretKey.seed (leafIndexAt index lay) :
        OracleComp HashSpec (Fin (layerHeight lay) → Digest)) := by
  unfold Seeded.layerPath
  split
  · next h =>
    obtain rfl : lay = topLayer := Fin.ext h
    rw [evalWithAnswerFn_pure, treeIndexAt_top]
    exact hkept _ (kept_leafIndexAt index hland topLayer)
  · rfl

end leanSphincs.Completeness
