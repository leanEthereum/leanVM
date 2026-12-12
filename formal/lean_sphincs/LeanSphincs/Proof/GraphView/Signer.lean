module

public import LeanSphincs.Proof.GraphView.EncodingPreparation
public import LeanSphincs.Proof.LazyRun.GraphRows
public import LeanSphincs.Proof.GraphView.Correctness

@[expose] public section

/-! Signature assembly from public structural labels and explicit coordinate disclosures. The FORS opening
reveals, for every tree, the secret of the selected leaf, the leaf itself and the value of its sibling leaf;
the paths above the first level are public structural labels. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.GraphView

variable [Params] [ShakeTable]
open Concrete Completeness Graph GraphCorrectness HiddenGraph Prefix PrunedGraph

attribute [local irreducible] firstEncoding encodingAttemptLimit Seeded.forsKey Seeded.forsOpen
  Seeded.treePath Seeded.layerPath Seeded.treeNodes Seeded.signLayer chainWalk sequenceFin encode
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

/-- The values the graph view fixes: the public key, the trees' roots and paths, the FORS keys and paths.
The FORS path is fixed above its first level only: the level 0 entry (the value of the sibling leaf) is
revealed by the signer, and `forsPath` holds `0` there. -/
structure PublicData where
  root : Digest
  forsKey : Index → ForsKey
  treeRoot : Layer → TreeIndex → Digest
  treePath : (lay : Layer) → TreeIndex → LeafIndex → Fin (layerHeight lay) → Digest
  forsPath : Index → FTree → FLeaf → Fin forsHeight → Digest

/-- The message of a key: the root of the tree below it, or the FORS key at the bottom layer. -/
def PublicData.keyMessage (data : PublicData) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    HashInput :=
  if hbelow : lay.val + 1 < numLayers then
    rootPayload (data.treeRoot ⟨lay.val + 1, hbelow⟩ (childTree lay tree leaf))
  else rootPayload (data.forsKey (childTree lay tree leaf))

def publicData (labels : CanonicalGraphLabels) : PublicData where
  root := truncateHash (labels (treePosition topLayer rootTree (layerHeight topLayer)
    (layerHeight_le _) ⟨0, Nat.two_pow_pos _⟩))
  forsKey := fun index => keyLabels labels index
  treeRoot := fun lay tree => truncateHash (labels (treePosition lay tree (layerHeight lay)
    (layerHeight_le lay) ⟨0, Nat.two_pow_pos _⟩))
  treePath := fun lay tree leaf level => truncateHash (labels
    (treePosition lay tree level.val (Nat.le_of_lt (level.isLt.trans_le (layerHeight_le lay)))
      ⟨Nat.xor (leaf.val / 2 ^ level.val) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt) one_lt_leaf_capacity⟩))
  forsPath := fun index κ leaf level => if level.val = 0 then 0 else truncateHash (labels
    (forsPosition index κ level.val (Nat.le_of_lt level.isLt)
      ⟨Nat.xor (leaf.val / 2 ^ level.val) 1,
        Nat.xor_lt_two_pow ((Nat.div_le_self _ _).trans_lt leaf.isLt)
          (Nat.one_lt_two_pow (by have := Params.forsHeight_ge; omega))⟩))

structure DataCorrect (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) : Prop where
  root : data.root = evalWithAnswerFn f
    (Seeded.treeRoot parameter topLayer rootTree seed : OracleComp HashSpec Digest)
  forsKey : ∀ index, data.forsKey index = evalWithAnswerFn f
    (Seeded.forsKey parameter index seed : OracleComp HashSpec ForsKey)
  treeRoot : ∀ lay tree, TreeActive lay tree → data.treeRoot lay tree = evalWithAnswerFn f
    (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest)
  treePath : ∀ lay tree leaf, KeyActive lay tree leaf → data.treePath lay tree leaf =
    evalWithAnswerFn f (Seeded.treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest))
  forsPath : ∀ index κ leaf (level : Fin forsHeight), 0 < level.val →
    data.forsPath index κ leaf level = Fors.canonicalPath f parameter index κ seed leaf level

theorem publicData_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels)
    (hconsistent : Consistent f parameter seed labels)
    (hboundary : BoundaryCorrect parameter seed labels) :
    DataCorrect f parameter seed (publicData labels) := by
  constructor
  · exact tree_root_value f parameter seed labels hconsistent hboundary topLayer rootTree
      (treeActive_rootTree)
  · exact fors_key_value f parameter seed labels hconsistent
  · intro lay tree htree
    exact tree_root_value f parameter seed labels hconsistent hboundary lay tree htree
  · intro lay tree leaf hactive
    funext level
    simpa only [publicData, canonicalTreePath, dite_eq_left level.isLt] using
      tree_path_sibling f parameter seed labels hconsistent hboundary lay tree
        leaf hactive level.val level.isLt
  · intro index κ leaf level hpos
    have h := fors_path_sibling f parameter seed labels hconsistent index κ leaf level.val level.isLt
    simpa only [publicData, Fors.extendPath, dite_eq_left level.isLt, ite_eq_right (Nat.ne_of_gt hpos)] using h

theorem DataCorrect.keyMessage {f : QueryImpl HashSpec Id} {parameter : PublicParameter}
    {seed : MasterSeed} {data : PublicData} (hdata : DataCorrect f parameter seed data)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (hactive : KeyActive lay tree leaf) :
    data.keyMessage lay tree leaf = evalWithAnswerFn f
      (Seeded.keyMessage parameter seed lay tree leaf : OracleComp HashSpec HashInput) := by
  unfold PublicData.keyMessage Seeded.keyMessage
  by_cases hbelow : lay.val + 1 < numLayers
  · rw [dite_eq_left hbelow, dite_eq_left hbelow,
      hdata.treeRoot _ _ (treeActive_child lay tree leaf hactive hbelow)]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  · rw [dite_eq_right hbelow, dite_eq_right hbelow, hdata.forsKey]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

def CoordinatesCorrect (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (table : HiddenGraph.Table) : Prop :=
  (∀ lay tree leaf, KeyActive lay tree leaf → ∀ chain position,
    table (.chain lay tree leaf chain position) =
      Chain.honestChain f parameter lay tree leaf chain
        (Completeness.otsSecret f parameter lay tree leaf seed chain) position.val) ∧
  (∀ index κ leaf, table (.fors index κ leaf 0) = Completeness.forsSecretValue f parameter index κ seed leaf ∧
    table (.fors index κ leaf 1) = Completeness.forsLeafValue f parameter index κ seed leaf)

theorem coordinates_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (labels : CanonicalGraphLabels)
    (hconsistent : Consistent f parameter seed labels) :
    CoordinatesCorrect f parameter seed
      (coordinates (otsSecrets f parameter seed) (ftsSecrets f parameter seed) labels) := by
  constructor
  · intro lay tree leaf hactive chain position
    by_cases hz : position.val = 0
    · simp only [coordinates, hz, ↓reduceDIte, Chain.honestChain, chainWalk]
      rfl
    · rw [coordinates, dite_eq_right hz]
      have hstep : position.val - 1 < chainLength - 1 := by have := position.isLt; omega
      have h := chain_value f parameter seed labels hconsistent lay tree leaf hactive
        chain ⟨position.val - 1, hstep⟩
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ position.val), otsSecrets] using h
  · intro index κ leaf
    exact ⟨rfl, fleaf_value f parameter seed labels hconsistent index κ leaf⟩

abbrev HashViewSpec := HashSpec + (Coordinate →ₒ Digest)

def fixedView (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) : QueryImpl HashViewSpec Id :=
  f + (show QueryImpl (Coordinate →ₒ Digest) Id from table)

/-- The coordinates the opening of one tree reveals, in order: the secret of the leaf, its value, the value of
its sibling. -/
def treeCoordinate (index : Index) (κ : FTree) (leaf : FLeaf) : Fin 3 → Coordinate :=
  ![.fors index κ leaf 0, .fors index κ leaf 1, .fors index κ (sib leaf) 1]

omit [ShakeTable] in
theorem treeCoordinate_cases (index : Index) (κ : FTree) (leaf : FLeaf) (k : Fin 3) :
    treeCoordinate index κ leaf k = .fors index κ leaf 0 ∨ treeCoordinate index κ leaf k = .fors index κ leaf 1 ∨
      treeCoordinate index κ leaf k = .fors index κ (sib leaf) 1 := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- One tree's path: the revealed value of the sibling leaf at level 0, the public labels above. -/
def treePathOf (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) (sibling : Digest) :
    Fin forsHeight → Digest :=
  fun level => if level.val = 0 then sibling else data.forsPath index κ leaf level

def layerSearch (parameter : PublicParameter) (data : PublicData) (index : Index) (lay : Layer) :
    OracleComp HashSpec (Option (Counter × Encoding)) :=
  ReferenceChoice.search parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0

def layerSignatures (data : PublicData) (index : Index) (found : Layer → Counter × Encoding)
    (values : Layer → ChainIndex → Digest) : (lay : Layer) → LayerSignature lay := fun lay =>
  ⟨(found lay).1, values lay, data.treePath lay (treeIndexAt index lay) (leafIndexAt index lay)⟩

/-- The FORS opening read from a coordinate table. -/
def assembledFors (data : PublicData) (table : HiddenGraph.Table) (index : Index)
    (leaves : FTree → FLeaf) : FTree → TreeOpening :=
  fun κ => ⟨table (.fors index κ (leaves κ) 0),
    treePathOf data index κ (leaves κ) (table (.fors index κ (sib (leaves κ)) 1))⟩

noncomputable def assembledEncodings (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (index : Index) : Option (Layer → Counter × Encoding) :=
  allSome fun lay => firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0

def assembledValues (table : HiddenGraph.Table) (index : Index) (found : Layer → Counter × Encoding) :
    Layer → ChainIndex → Digest := fun lay chain =>
  table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain))

noncomputable def assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (table : HiddenGraph.Table) (message : Message) (randomness : Randomness) :
    Option Signature :=
  let digest := evalWithAnswerFn f (messageDigest parameter data.root message randomness :
    OracleComp HashSpec MessageDigest)
  let index := digestIndex digest
  (assembledEncodings f parameter data index).map fun found =>
    ⟨randomness, assembledFors data table index (digestLeaves digest),
      layerSignatures data index found (assembledValues table index found)⟩

theorem eval_forsOpen_assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (index : Index) (leaves : FTree → FLeaf) :
    evalWithAnswerFn f (Seeded.forsOpen parameter index leaves seed :
      OracleComp HashSpec (FTree → TreeOpening)) = assembledFors data table index leaves := by
  funext κ
  simp only [Seeded.forsOpen, eval_sequenceFin, eval_treeOpen, assembledFors, (htable.2 _ _ _).1,
    (htable.2 _ _ _).2]
  congr 1
  funext level
  unfold treePathOf
  by_cases hlevel : level.val = 0
  · rw [ite_eq_left hlevel, ← Completeness.forsNodeValue_zero, hlevel]
    congr 1
    rw [pow_zero, Nat.div_one]
    rfl
  · rw [ite_eq_right hlevel, hdata.forsPath index κ (leaves κ) level (Nat.pos_of_ne_zero hlevel)]
    rfl

theorem eval_signLayer_assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table) (root : Digest) {prf : HashOutput} (index : Index)
    (hland : Landed index) (lay : Layer) :
    evalWithAnswerFn f (Seeded.signLayer (Completeness.honestKey f seed parameter root prf) index lay :
      OracleComp HashSpec (Option (LayerSignature lay))) =
    (firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0).map
      fun pair => (⟨pair.1, fun chain => table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay)
        chain (pair.2 chain)), data.treePath lay (treeIndexAt index lay) (leafIndexAt index lay)⟩ :
          LayerSignature lay) := by
  have hactive : KeyActive lay (treeIndexAt index lay) (leafIndexAt index lay) :=
    ⟨index, hland, rfl, rfl⟩
  have hchains (word : Encoding) :
      (fun chain => table (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain (word chain))) =
      (fun chain => evalWithAnswerFn f (chainWalk parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) chain 0 (word chain).val
          (Completeness.otsSecret f parameter lay (treeIndexAt index lay) (leafIndexAt index lay) seed chain) :
            OracleComp HashSpec Digest)) := by
    funext chain
    exact htable.1 _ _ _ hactive chain (word chain)
  have hpath : evalWithAnswerFn f (Seeded.layerPath (Completeness.honestKey f seed parameter root prf) lay
      (treeIndexAt index lay) (leafIndexAt index lay) :
        OracleComp HashSpec (Fin (layerHeight lay) → Digest)) =
      evalWithAnswerFn f (Seeded.treePath parameter lay (treeIndexAt index lay) seed
        (leafIndexAt index lay) : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) :=
    Completeness.eval_layerPath f _ (Completeness.keptCorrect_honestKey f seed parameter root prf)
      index hland lay
  simp only [Seeded.signLayer, Seeded.layerMessage, evalWithAnswerFn_bind, Seeded.otsSign,
    otsSignFrom_eq_firstEncoding, ← hdata.keyMessage lay _ _ hactive, hdata.treePath _ _ _ hactive,
    hchains]
  cases firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0 <;>
    simp only [Option.map_none, Option.map_some, evalWithAnswerFn_pure, evalWithAnswerFn_bind,
      derivedSecrets, Completeness.otsSecret, hpath]

theorem eval_finishSign_assembled (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data)
    (htable : CoordinatesCorrect f parameter seed table)
    (message : Message) (randomness : Randomness)
    (hland : Landed (digestIndex (evalWithAnswerFn f
      (messageDigest parameter data.root message randomness : OracleComp HashSpec MessageDigest))))
    {prf : HashOutput} :
    evalWithAnswerFn f (Seeded.finishSign (Completeness.honestKey f seed parameter data.root prf) message randomness) =
      assembled f parameter data table message randomness := by
  simp only [Seeded.finishSign, assembled, evalWithAnswerFn_bind, sequenceLayers,
    Completeness.eval_sequenceDep,
    eval_signLayer_assembled f parameter seed data table hdata htable _ _ hland,
    Completeness.allSome_map, eval_forsOpen_assembled f parameter seed data table hdata htable,
    assembledEncodings]
  cases allSome fun lay : Layer => firstEncoding f parameter lay
      (treeIndexAt (digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest))) lay)
      (leafIndexAt (digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
        OracleComp HashSpec MessageDigest))) lay)
      (data.keyMessage lay _ _) encodingAttemptLimit 0 <;>
    simp only [Option.map_none, Option.map_some, evalWithAnswerFn_pure]
  rfl

end leanSphincs.Security.GraphView
