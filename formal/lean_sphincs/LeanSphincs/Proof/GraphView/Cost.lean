module

public import LeanSphincs.Proof.GraphView.Signer
public import LeanSphincs.Proof.GraphView.HashCalls

@[expose] public section

section

/-! The source oracle of the graph-reveal signer on a fixed answer function and coordinate
table: private draws are uniform, and hash and reveal queries are answered by the fixed view. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Seeded.finishSign digestAttemptLimit
set_option backward.isDefEq.respectTransparency false

noncomputable def fixedSource (f : QueryImpl HashSpec Id) (table : HiddenGraph.Table) :
    QueryImpl HiddenGraph.SourceSpec PMF :=
  (fun input => Cslib.Probability.PMF.uniformOfFintype (unifSpec.Range input) : QueryImpl unifSpec PMF) +
    (fixedView f table).liftTarget PMF

end leanSphincs.Security.GraphView

end

section

/-! Exact honest hash costs for the graph-reveal signer. The simulation keeps the message and encoding
queries and counts the remaining internal work in ticks, including the work before a failed WOTS search. -/

open OracleComp OracleSpec

namespace leanSphincs.Security.GraphView

variable [Params] [ShakeTable]
open Concrete Completeness Prefix PrunedGraph
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] firstEncoding ReferenceChoice.search encodingAttemptLimit
  Seeded.forsKey Seeded.forsOpen Seeded.treePath Seeded.treeNodes Seeded.otsSignFrom Seeded.signLayer
  chainWalk sequenceFin encode Seeded.treeRoot Seeded.forsNode

/-- The cost of the FORS key: per tree one derivation, `2^a` leaf hashes and `2^a - 1` nodes; then `T_k`. -/
def forsKeyCost : Nat := forsTrees * (1 + (2 ^ (forsHeight + 1) - 1)) + 1

/-- The cost of opening one tree: one derivation, then the path nodes, `2^(z+1) - 1` calls at height `z`. -/
def treeOpenCost : Nat :=
  1 + ∑ level : Fin forsHeight, (2 ^ (level.val + 1) - 1)

theorem hashCalls_forsKey_exact (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (seed : MasterSeed) :
    hashCalls f (Seeded.forsKey parameter index seed : OracleComp HashSpec ForsKey) = forsKeyCost :=
  hashCalls_forsKey f parameter index seed

theorem hashCalls_treeOpen_exact (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (κ : FTree) (leaf : FLeaf) (seed : MasterSeed) :
    hashCalls f (Seeded.treeOpen parameter index κ leaf seed : OracleComp HashSpec TreeOpening) =
      treeOpenCost := by
  simp only [Seeded.treeOpen, hashCalls_bind, hashCalls_forsSecrets,
    hashCalls_sequenceFin, hashCalls_pure, Nat.add_zero, treeOpenCost]
  congr 1
  refine Finset.sum_congr rfl fun level _ => ?_
  exact hashCalls_forsNode f parameter index κ _ level.val _ (Nat.le_of_lt level.isLt)

theorem hashCalls_forsOpen_exact (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (leaves : FTree → FLeaf) (seed : MasterSeed) :
    hashCalls f (Seeded.forsOpen parameter index leaves seed :
      OracleComp HashSpec (FTree → TreeOpening)) = forsTrees * treeOpenCost := by
  simp only [Seeded.forsOpen, hashCalls_sequenceFin, hashCalls_treeOpen_exact, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The published values of a WOTS+C signature cost one derivation and `T = 340` chain steps: 341 calls. -/
def publishedCost : Nat := 1 + targetSum

theorem hashCalls_published_values (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) (word : Encoding)
    (hword : TargetSum.Valid word) :
    hashCalls f (do
      let secrets ← (Seeded.otsSecrets parameter lay tree leaf seed : OracleComp HashSpec (ChainIndex → Digest))
      sequenceFin fun chain => chainWalk parameter lay tree leaf chain 0 (word chain).val (secrets chain)) =
      publishedCost := by
  simp only [hashCalls_sequenceFin, hashCalls_bind, hashCalls_otsSecrets]
  have hwalk (chain : ChainIndex) (value : Digest) :
      hashCalls f (chainWalk parameter lay tree leaf chain 0 (word chain).val value :
        OracleComp HashSpec Digest) = (word chain).val :=
    hashCalls_chainWalk f parameter lay tree leaf chain 0 (word chain).val value
      (by have := (word chain).isLt; omega)
  simp only [hwalk]
  change 1 + TargetSum.sum word = publishedCost
  rw [show TargetSum.sum word = targetSum from hword]
  rfl

theorem eval_signLayer_isSome (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (index : Index)
    (lay : Layer) :
    (evalWithAnswerFn f (Seeded.signLayer sk index lay :
      OracleComp HashSpec (Option (LayerSignature lay)))).isSome =
    (firstEncoding f sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (Completeness.layerMessageValue f sk index lay) encodingAttemptLimit 0).isSome := by
  simp only [Seeded.signLayer, evalWithAnswerFn_bind, Seeded.otsSign, otsSignFrom_eq_firstEncoding,
    Completeness.layerMessageValue]
  cases firstEncoding f sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (evalWithAnswerFn f (Seeded.layerMessage sk index lay : OracleComp HashSpec HashInput))
      encodingAttemptLimit 0 <;>
    simp only [Option.map_none, Option.map_some, evalWithAnswerFn_pure, evalWithAnswerFn_bind,
      Option.isSome_none, Option.isSome_some]

theorem hashCalls_otsSignFrom_search (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput)
    (attempts start : Nat) :
    hashCalls f (Seeded.otsSignFrom parameter lay tree leaf seed message attempts start :
      OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) =
      hashCalls f (ReferenceChoice.search parameter lay tree leaf message attempts start) +
        if (firstEncoding f parameter lay tree leaf message attempts start).isSome then publishedCost
        else 0 := by
  induction attempts generalizing start with
  | zero => simp only [Seeded.otsSignFrom, ReferenceChoice.search, firstEncoding, hashCalls_pure,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  | succ attempts ih =>
      cases he : evalWithAnswerFn f (encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) with
      | none =>
          simp only [Seeded.otsSignFrom, ReferenceChoice.search, firstEncoding,
            hashCalls_bind, hashCalls_encode, he, ih]
          omega
      | some word =>
          have hvalid := EncodingCode.decode_valid (Wots.decode_of_encode f parameter lay tree leaf
            message (BitVec.ofNat counterBits start) word he)
          have hpub := hashCalls_published_values f parameter lay tree leaf seed word hvalid
          rw [hashCalls_bind] at hpub
          simp only [Seeded.otsSignFrom, ReferenceChoice.search, firstEncoding,
            hashCalls_bind, hashCalls_encode, he, hashCalls_pure, hpub,
            Option.isSome_some, ↓reduceIte, Nat.add_zero]

/-- The cost of the path of a layer: one derivation of its surrogates, if any, and the kept nodes. -/
def treePathCost (lay : Layer) : Nat :=
  surrogatesCost lay +
    ∑ level : Fin (layerHeight lay), if level.val < keptHeight lay then leafCost * 2 ^ level.val - 1 else 0

theorem hashCalls_treePath_exact (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (seed : MasterSeed) :
    hashCalls f (Seeded.treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) = treePathCost lay := by
  simp only [Seeded.treePath, hashCalls_bind, hashCalls_surrogates, hashCalls_sequenceFin,
    treePathCost]
  congr 1
  apply Finset.sum_congr rfl
  intro level _
  split
  · exact hashCalls_treeNode f parameter lay tree seed _ _
  · rfl

/-- The cost of the path the signer attaches: none at the top layer, read from the key. -/
def layerPathCost (lay : Layer) : Nat := if lay.val = 0 then 0 else treePathCost lay

theorem hashCalls_layerPath_exact (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    hashCalls f (Seeded.layerPath sk lay tree leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) = layerPathCost lay := by
  unfold Seeded.layerPath layerPathCost
  split
  · exact hashCalls_pure f _
  · exact hashCalls_treePath_exact f _ _ _ _ _

/-- The cost of a key's message: the root of the tree below it, or the FORS key at the bottom layer. -/
def keyMessageCost (lay : Layer) : Nat :=
  if lay.val + 1 < numLayers then leafCost * 2 ^ lowerHeight - 1 else forsKeyCost

set_option maxRecDepth 100000 in
theorem hashCalls_keyMessage (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    hashCalls f (Seeded.keyMessage parameter seed lay tree leaf : OracleComp HashSpec HashInput) =
      keyMessageCost lay := by
  unfold Seeded.keyMessage keyMessageCost
  by_cases hbelow : lay.val + 1 < numLayers
  · have hne : (⟨lay.val + 1, hbelow⟩ : Layer).val ≠ 0 := Nat.succ_ne_zero _
    rw [dite_eq_left hbelow, ite_eq_left hbelow, hashCalls_bind, hashCalls_treeRoot,
      surrogatesCost_of_ne_top _ hne, keptHeight_of_ne_top _ hne, layerHeight_of_ne_top _ hne,
      Nat.sub_self]
    simp only [hashCalls_pure, Nat.zero_add, Nat.add_zero]
  · rw [dite_eq_right hbelow, ite_eq_right hbelow, hashCalls_bind, hashCalls_forsKey_exact, hashCalls_pure, Nat.add_zero]

theorem hashCalls_signLayer_exact (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (index : Index) (lay : Layer) :
    hashCalls f (Seeded.signLayer sk index lay : OracleComp HashSpec (Option (LayerSignature lay))) =
      keyMessageCost lay + hashCalls f (ReferenceChoice.search sk.parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) (Completeness.layerMessageValue f sk index lay) encodingAttemptLimit 0) +
      if (firstEncoding f sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
        (Completeness.layerMessageValue f sk index lay) encodingAttemptLimit 0).isSome then
          publishedCost + layerPathCost lay else 0 := by
  unfold Completeness.layerMessageValue
  rw [Seeded.signLayer, hashCalls_bind, Seeded.layerMessage, hashCalls_keyMessage]
  simp only [Seeded.otsSign, hashCalls_bind, hashCalls_otsSignFrom_search,
    otsSignFrom_eq_firstEncoding]
  generalize evalWithAnswerFn f (Seeded.keyMessage sk.parameter sk.seed lay (treeIndexAt index lay)
    (leafIndexAt index lay) : OracleComp HashSpec HashInput) = message
  cases hs : firstEncoding f sk.parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      message encodingAttemptLimit 0 <;>
    simp only [Option.map_none, Option.map_some, Option.isSome_none, Option.isSome_some,
      Bool.false_eq_true, ↓reduceIte, hashCalls_pure, hashCalls_bind, hashCalls_layerPath_exact,
      Nat.add_zero]
  omega

noncomputable def layerHashCost (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (index : Index) (lay : Layer) : Nat :=
  keyMessageCost lay + hashCalls f (layerSearch parameter data index lay) +
    if (firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
      (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0).isSome
    then publishedCost + layerPathCost lay else 0

noncomputable def layerFound (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (index : Index) (lay : Layer) : Bool :=
  (firstEncoding f parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    (data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay)) encodingAttemptLimit 0).isSome

noncomputable def finishHashCost (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (data : PublicData) (message : Message) (randomness : Randomness) : Nat :=
  let index := digestIndex (evalWithAnswerFn f
    (messageDigest parameter data.root message randomness : OracleComp HashSpec MessageDigest))
  digestCalls + forsTrees * treeOpenCost +
    seqCost (layerFound f parameter data index) (layerHashCost f parameter data index)

/-- A signature costs the digest calls, the FORS opening, then the layers until the first failed search. -/
theorem hashCalls_finishSign_exact (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (hdata : DataCorrect f parameter seed data)
    (message : Message) (randomness : Randomness)
    (hland : Landed (digestIndex (evalWithAnswerFn f
      (messageDigest parameter data.root message randomness : OracleComp HashSpec MessageDigest))))
    {prf : HashOutput} :
    hashCalls f (Seeded.finishSign (Completeness.honestKey f seed parameter data.root prf) message randomness) =
      finishHashCost f parameter data message randomness := by
  simp only [Seeded.finishSign, hashCalls_bind, hashCalls_messageDigest, hashCalls_forsOpen_exact,
    finishHashCost]
  generalize digestIndex (evalWithAnswerFn f (messageDigest parameter data.root message randomness :
    OracleComp HashSpec MessageDigest)) = index at hland ⊢
  have hmsg : ∀ lay : Layer, Completeness.layerMessageValue f (Completeness.honestKey f seed parameter data.root prf) index lay =
      data.keyMessage lay (treeIndexAt index lay) (leafIndexAt index lay) := fun lay =>
    (hdata.keyMessage lay _ _ ⟨index, hland, rfl, rfl⟩).symm
  have hlayers : hashCalls f (sequenceLayers fun lay => Seeded.signLayer (Completeness.honestKey f seed parameter data.root prf) index lay) =
      seqCost (layerFound f parameter data index) (layerHashCost f parameter data index) := by
    rw [hashCalls_sequenceLayers]
    congr 1
    · funext lay
      rw [eval_signLayer_isSome]
      simp only [layerFound, ← hmsg lay]
    · funext lay
      rw [hashCalls_signLayer_exact, hmsg lay]
      rfl
  rw [← hlayers]
  cases evalWithAnswerFn f (sequenceLayers fun lay => Seeded.signLayer (Completeness.honestKey f seed parameter data.root prf)
      index lay) <;> simp only [hashCalls_pure] <;> omega

end leanSphincs.Security.GraphView

end
