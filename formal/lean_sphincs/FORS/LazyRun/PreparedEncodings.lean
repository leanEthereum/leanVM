module

public import FORS.GraphView.Cost
import all PolyFun.PFunctor.Handler.Instrumentation
public import FORS.Scheme.RandomOracle
public import Mathlib.Data.Set.Finite.List

/-!
# Prepared encodings

In parts:

* Counted game
* The crate's algorithms against FORS's, on a fixed answer function
* Internalize
* Eager oracle
* Memo
* Prepared sample
* Internalize game
* Cost program
* Until seed
* Seed free game
* Win value
* Seed elimination
* The crate's algorithms make short queries only
* Until hidden
* Hidden oracle
* Resample
* Outside table
* Short queries
* Rich program
* Run support
* Prepared encodings
-/

/-! ## Counted game -/
@[expose] public section

section

/-! The counted graph-reveal signer. Its final assembly preserves the joint law of the actual
signature and its original hash cost on a fixed answer function. Internal graph work is charged
even when encoding exhausts. -/

open OracleComp OracleSpec

namespace FORS.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph
attribute [local irreducible] firstEncoding ReferenceChoice.search encodingAttemptLimit
  Seeded.finishSign digestAttemptLimit sequenceFin

abbrev CostSpec := HiddenCost.SourceCostSpec HashInput HashOutput Coordinate

theorem fixedWorldCost_lift_hash (f : QueryImpl HashSpec Id)
    {α : Type} (computation : OracleComp HashSpec α) :
    simulateQ (fixedWorldCost f) (liftM computation : OracleComp OracleWorld α) =
      WriterT.mk (PMF.pure (evalWithAnswerFn f computation,
        Multiplicative.ofAdd (hashCalls f computation))) := by
  apply WriterT.ext
  have hcount : (simulateQ (fixedWorldCost f)
      (liftM computation : OracleComp OracleWorld α)).run =
      simulateQ (fixedHashWorld f) (Common.QueryCount.counted SourceHash
        (liftM computation : OracleComp OracleWorld α)) := by
    rw [Common.QueryCount.simulate_withCost]
    congr 2
    funext input
    cases input <;> simp only [fixedWorldCost, QueryImpl.withAddCost_apply] <;> rfl
  rw [hcount, fixedHashWorld_counted_lift_hash]
  rfl

/-- One tree's opening at the cost level: its secret and leaf are revealed, the path is public. -/
noncomputable def treeCostSource (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) :
    OracleComp CostSpec TreeOpening := do
  let values ← sequenceFin fun k : Fin 2 =>
    HiddenCost.reveal (H := Empty) (D := HashInput) (R := HashOutput) (.fors index κ leaf k)
  return ⟨values 0, data.forsPath index κ leaf⟩

/-- The counter search of one layer at the cost level: the honest cost of the key's message is
charged first, and on success the chain values and the path. -/
noncomputable def layerCostSearch (parameter : PublicParameter) (data : PublicData) (index : Index)
    (lay : Layer) : OracleComp CostSpec (Option (Counter × Encoding)) := do
  let found ← liftM (layerSearch parameter data index lay)
  match found with
  | some pair => do
      HiddenCost.tick (192 + treePathCost lay + recoverCost lay)
      return some pair
  | none => return none

noncomputable def finishCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) (randomness : Randomness) : OracleComp CostSpec (Option Signature) := do
  let digest ← liftM (messageDigest parameter data.root message randomness :
    OracleComp HashSpec MessageDigest)
  HiddenCost.tick (forsTrees * treeOpenCost + forsRecoverCost)
  let index := digestIndex digest
  let some found ← sequenceDep (α := fun _ => Counter × Encoding) (layerCostSearch parameter data index)
    | return none
  let values ← sequenceFin fun lay : Layer => sequenceFin fun chain => HiddenCost.reveal
    (.chain lay (treeIndexAt index lay) (leafIndexAt index lay) chain ((found lay).2 chain))
  let opening ← sequenceFin fun κ => treeCostSource data index κ (digestLeaves digest κ)
  return some ⟨randomness, opening, layerSignatures data index found values⟩

/-- The scan from a start with a step: no randomness. -/
noncomputable def signCostSourceLoop (parameter : PublicParameter) (data : PublicData)
    (message : Message) (step : Randomness) : Nat → Randomness → OracleComp CostSpec (Option Signature)
  | 0, _ => pure none
  | attempts + 1, randomness => do
      let first ← liftM (messageDigestCall parameter data.root message randomness firstCall :
        OracleComp HashSpec HashOutput)
      if Landed parameter (blockIndex first) then
        finishCostSource parameter data message randomness
      else signCostSourceLoop parameter data message step attempts (randomness + step)

/-- The step of the walk of `message`. -/
def PublicData.step (data : PublicData) (message : Message) : Randomness := walkStep (data.steps message)

/-- One uniform start, then the scan with the message's step. -/
noncomputable def signCostSource (parameter : PublicParameter) (data : PublicData)
    (message : Message) : OracleComp CostSpec (Option Signature) := do
  let start ← liftM ($ᵗ Randomness : ProbComp Randomness)
  signCostSourceLoop parameter data message (data.step message) digestAttemptLimit start

end FORS.Security.GraphView

end

section

/-! The counted graph signer composed through an arbitrary adaptive adversary and the actual
verifier: explicit-reveal cost programs for the interaction, the rest of the game and the whole
game, which retain the strong signing log, and the cost of key generation on a fixed answer
function. -/

open OracleComp OracleSpec
namespace FORS.Security.GraphView

variable [Params]
open Concrete Completeness Prefix HiddenGraph SeedCoupling
attribute [local irreducible] signCostSource Seeded.keygenFromSeed

def ordinaryCostSource : QueryImpl OracleWorld (OracleComp CostSpec)
  | .inl request => liftM (CostSpec.query (.inl (.inl request)))
  | .inr request => liftM (CostSpec.query (.inl (.inr (.inl request))))

noncomputable def costInteraction (parameter : PublicParameter) (data : PublicData) :
    QueryImpl (OracleWorld + SigningSpec) (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)) :=
  ordinaryCostSource.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)) +
    QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
      (fun message => signCostSource parameter data message)

end FORS.Security.GraphView

end
end

@[expose] public section

/-!
## The crate's algorithms against FORS's, on a fixed answer function

On every answer function `f`, the crate's key generation and signer (`Crate.keygen`,
`Crate.sign`, `RandomOracle.lean`) give the public key and the signatures of FORS's
(`Seeded.keygen`, `Seeded.sign`), the signer with the key FORS's key generation gives
on `f` (`eval_keygen`, `eval_sign`). The crate builds each tree once, level by level, where
FORS's signer computes the siblings of a path and folds the path again; the crate also rebuilds the
top tree at each signature.
-/

open OracleComp

namespace FORS.Crate

variable [Params]

open Concrete Completeness Security.Prefix Security.GraphView

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

variable (f : QueryImpl HashSpec Id)

/-! ### Lists of computations -/

theorem eval_mapM {α β : Type} (φ : α → OracleComp HashSpec β) (l : List α) :
    evalWithAnswerFn f (l.mapM φ) = l.map fun a => evalWithAnswerFn f (φ a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih,
      List.map_cons]

/-! ### Merkle levels -/

theorem levelNode_cons_zero (below : List Digest) (rest : List (List Digest)) (j : Nat) :
    levelNode (below :: rest) 0 j = below.getD j 0 := rfl

theorem levelNode_cons_succ (below : List Digest) (rest : List (List Digest)) (z j : Nat) :
    levelNode (below :: rest) (z + 1) j = levelNode rest z j := rfl

section Merkle

variable (node : Nat → Nat → HashInput → OracleComp HashSpec Digest) (T : Nat → Nat → Digest)
  (H : Nat)

/-- The levels built from honest nodes are the honest nodes: node `j` of level `z` of the levels
over the nodes of height `height` is the node `j` at height `height + z`. -/
theorem levelNode_merkleLevelsFrom
    (hnode : ∀ h j, h < H → evalWithAnswerFn f (node (h + 1) j
      (nodePayload (T h (2 * j)) (T h (2 * j + 1)))) = T (h + 1) j) :
    ∀ remaining height (below : List Digest), height + remaining ≤ H →
      below.length = 2 ^ remaining → (∀ i < below.length, below.getD i 0 = T height i) →
      ∀ z ≤ remaining, ∀ j < 2 ^ (remaining - z),
        levelNode (evalWithAnswerFn f (merkleLevelsFrom node height below remaining)) z j =
          T (height + z) j := by
  intro remaining
  induction remaining with
  | zero =>
      intro height below _ hlen hbelow z hz j hj
      obtain rfl : z = 0 := by omega
      simp only [merkleLevelsFrom, evalWithAnswerFn_pure]
      rw [levelNode_cons_zero, Nat.add_zero]
      exact hbelow j (by simp at hj; omega)
  | succ remaining ih =>
      intro height below hH hlen hbelow z hz j hj
      simp only [merkleLevelsFrom, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_mapM]
      cases z with
      | zero =>
          rw [levelNode_cons_zero, Nat.add_zero]
          exact hbelow j (by rw [hlen]; exact hj)
      | succ z =>
          rw [levelNode_cons_succ]
          have hhalf : below.length / 2 = 2 ^ remaining := by rw [hlen, pow_succ]; omega
          rw [show height + (z + 1) = height + 1 + z by omega]
          exact ih (height + 1) _ (by omega) (by simp [hhalf])
            (fun i hi => by
              simp only [List.length_map, List.length_range] at hi
              rw [List.getD_eq_getElem _ _ (by simpa using hi)]
              simp only [List.getElem_map, List.getElem_range]
              have h1 : 2 * i < below.length := by omega
              have h2 : 2 * i + 1 < below.length := by omega
              rw [hbelow _ h1, hbelow _ h2]
              exact hnode height i (by omega))
            z (by omega) j (by simpa [Nat.add_sub_add_right] using hj)

end Merkle

theorem levelNode_merkleLevels (node : Nat → Nat → HashInput → OracleComp HashSpec Digest)
    (T : Nat → Nat → Digest) (H : Nat)
    (hnode : ∀ h j, h < H → evalWithAnswerFn f (node (h + 1) j
      (nodePayload (T h (2 * j)) (T h (2 * j + 1)))) = T (h + 1) j)
    (leaves : List Digest) (hlen : leaves.length = 2 ^ H)
    (hleaves : ∀ i < leaves.length, leaves.getD i 0 = T 0 i) (z : Nat) (hz : z ≤ H)
    (j : Nat) (hj : j < 2 ^ (H - z)) :
    levelNode (evalWithAnswerFn f (merkleLevels node leaves H)) z j = T z j := by
  have := levelNode_merkleLevelsFrom f node T H hnode H 0 leaves (by omega) hlen hleaves z hz j hj
  rwa [Nat.zero_add] at this

theorem getD_map_range {β : Type} (g : Nat → β) (n i : Nat) (d : β) (hi : i < n) :
    ((List.range n).map g).getD i d = g i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-! ### A layer's tree -/

theorem eval_otsPublicLeaf (key : ExpandedKey) (lay : Layer) (tree : TreeIndex) (i : Nat) :
    evalWithAnswerFn f (otsPublicLeaf key lay tree (leafOfNat i) : OracleComp HashSpec Digest) =
      node f key.publicSeed lay tree key.secretSeed 0 i := by
  simp only [otsPublicLeaf, Completeness.node, Seeded.treeNode, evalWithAnswerFn_bind]

theorem levelNode_treeLevels (key : ExpandedKey) (lay : Layer) (tree : TreeIndex) (z : Nat)
    (hz : z ≤ layerHeight lay) (j : Nat) (hj : j < 2 ^ (layerHeight lay - z)) :
    levelNode (evalWithAnswerFn f (treeLevels key lay tree : OracleComp HashSpec _)) z j =
      node f key.publicSeed lay tree key.secretSeed z j := by
  simp only [treeLevels, evalWithAnswerFn_bind]
  refine levelNode_merkleLevels f _ _ (layerHeight lay) (fun h j _ => ?_) _ (by simp [eval_mapM])
    (fun i hi => ?_) z hz j hj
  · rw [eval_tweakableHash, node_succ]
  · simp only [eval_mapM, List.length_map, List.length_range] at hi ⊢
    rw [getD_map_range _ _ _ _ hi, eval_otsPublicLeaf]

/-! ### FORS -/

theorem xor_one_lt {x n : Nat} (hn : 0 < n) (hx : x < 2 ^ n) : x ^^^ 1 < 2 ^ n :=
  Nat.xor_lt_two_pow hx (Nat.one_lt_two_pow (by omega))

theorem shiftRight_xor_lt {leaf H z : Nat} (hleaf : leaf < 2 ^ H) (hz : z < H) :
    (leaf >>> z) ^^^ 1 < 2 ^ (H - z) := by
  refine xor_one_lt (by omega) ?_
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
    Nat.sub_add_cancel hz.le]
  exact hleaf

theorem forsLeafOfNat_val (leaf : FLeaf) : forsLeafOfNat leaf.val = leaf :=
  Fin.ext (Nat.mod_eq_of_lt leaf.isLt)

theorem eval_forsNodeHash (key : ExpandedKey) (index : Index) (κ : FTree) (h j : Nat)
    (hh : h < forsHeight) :
    evalWithAnswerFn f (forsNodeHash key.publicSeed index κ (h + 1) j
      (nodePayload (forsNodeValue f key.publicSeed index κ key.secretSeed h (2 * j))
        (forsNodeValue f key.publicSeed index κ key.secretSeed h (2 * j + 1))) :
        OracleComp HashSpec Digest) =
      forsNodeValue f key.publicSeed index κ key.secretSeed (h + 1) j := by
  rw [forsNodeValue_succ f _ _ _ _ _ _ hh]
  simp only [forsNodeHash, Nat.add_sub_cancel, dite_eq_left hh, eval_tweakableHash]
  rfl

theorem eval_forsLeaf (key : ExpandedKey) (index : Index) (κ : FTree) (s : Nat) :
    evalWithAnswerFn f (forsLeafHash key.publicSeed index κ (forsLeafOfNat s)
      (evalWithAnswerFn f (prf key (.fors index κ (forsLeafOfNat s)) : OracleComp HashSpec Digest)) :
        OracleComp HashSpec Digest) =
      forsNodeValue f key.publicSeed index κ key.secretSeed 0 s := by
  simp only [forsNodeValue, Seeded.forsNode, Seeded.forsSecret, evalWithAnswerFn_bind, prf]
  rfl

theorem eval_forsTreeOpen (key : ExpandedKey) (index : Index) (κ : FTree) (leaf : FLeaf) :
    evalWithAnswerFn f (forsTreeOpen key index κ leaf : OracleComp HashSpec (Digest × TreeOpening)) =
      (rootValue f key.publicSeed index key.secretSeed κ,
        evalWithAnswerFn f (Seeded.treeOpen key.publicSeed index κ leaf key.secretSeed :
          OracleComp HashSpec TreeOpening)) := by
  have hlevels : ∀ z ≤ forsHeight, ∀ j < 2 ^ (forsHeight - z),
      levelNode (evalWithAnswerFn f (merkleLevels (forsNodeHash key.publicSeed index κ)
        ((List.range (2 ^ forsHeight)).map fun s => evalWithAnswerFn f
          (forsLeafHash key.publicSeed index κ (forsLeafOfNat s)
            (((List.range (2 ^ forsHeight)).map fun s => evalWithAnswerFn f
              (prf key (.fors index κ (forsLeafOfNat s)) : OracleComp HashSpec Digest)).getD s 0) :
            OracleComp HashSpec Digest)) forsHeight : OracleComp HashSpec _)) z j =
        forsNodeValue f key.publicSeed index κ key.secretSeed z j := by
    intro z hz j hj
    refine levelNode_merkleLevels f _ _ forsHeight (fun h j hh => eval_forsNodeHash f key index κ h j hh)
      _ (by simp) (fun i hi => ?_) z hz j hj
    simp only [List.length_map, List.length_range] at hi
    rw [getD_map_range _ _ _ _ hi, getD_map_range _ _ _ _ hi, eval_forsLeaf]
  simp only [forsTreeOpen, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_mapM, eval_treeOpen]
  refine Prod.ext ?_ ?_
  · exact hlevels forsHeight le_rfl 0 (by simp)
  · simp only
    congr 1
    · rw [getD_map_range _ _ _ _ leaf.isLt, forsLeafOfNat_val]
      simp only [forsSecretValue, Seeded.forsSecret, prf]
    · funext z
      rw [hlevels z.val z.isLt.le _ (shiftRight_xor_lt leaf.isLt z.isLt), Nat.shiftRight_eq_div_pow]
      rfl

theorem eval_forsOpen (key : ExpandedKey) (index : Index) (leaves : FTree → FLeaf) :
    evalWithAnswerFn f (forsOpen key index leaves : OracleComp HashSpec (Digest × (FTree → TreeOpening))) =
      (evalWithAnswerFn f (Seeded.forsKey key.publicSeed index key.secretSeed : OracleComp HashSpec Digest),
        evalWithAnswerFn f (Seeded.forsOpen key.publicSeed index leaves key.secretSeed :
          OracleComp HashSpec (FTree → TreeOpening))) := by
  simp only [forsOpen, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_sequenceFin,
    eval_forsTreeOpen, forsKey_eq, Seeded.forsOpen]

/-! ### Key generation -/

/-- FORS's key keeps every tree whole (`Params.full`). -/
theorem keptHeight_full (lay : Layer) : keptHeight lay = layerHeight lay := by
  by_cases h : lay.val = 0
  · have hl : lay = topLayer := Fin.ext h
    subst hl
    rw [keptHeight_top, layerHeight_top, Params.full]
    have := maxLayerHeight_add
    omega
  · exact keptHeight_of_ne_top lay h

theorem keptPosition_full (parameter : PublicParameter) (lay : Layer) :
    keptPosition parameter lay = 0 := by
  unfold keptPosition
  split
  · exact subtreePosition_eq_zero parameter
  · rfl

theorem eval_treeRoot_full (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) :
    evalWithAnswerFn f (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest) =
      node f parameter lay tree seed (layerHeight lay) 0 := by
  simp only [Seeded.treeRoot, keptHeight_full, Nat.sub_self, Seeded.spineNode, keptPosition_full]
  rfl

/-- The key FORS's key generation gives, as the crate's expanded key. -/
def keyOf (sk : Seeded.SecretKey) : ExpandedKey := ⟨sk.seed, sk.prf, sk.parameter⟩

theorem eval_expandKey (seed : MasterSeed) :
    evalWithAnswerFn f (expandKey seed : OracleComp HashSpec ExpandedKey) =
      keyOf (evalWithAnswerFn f (Seeded.keygen seed)).2 := by
  simp only [expandKey, Seeded.keygen, Seeded.keygenFromSeed, derivePublicSeed, derivePrf,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_oracleHash, keyOf]

theorem eval_keygen_snd_root (seed : MasterSeed) :
    (evalWithAnswerFn f (Seeded.keygen seed)).2.root =
      node f (evalWithAnswerFn f (Seeded.keygen seed)).2.parameter topLayer rootTree seed
        (layerHeight topLayer) 0 := by
  simp only [Seeded.keygen, Seeded.keygenFromSeed, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_treeRoot_full]

theorem eval_keygen_snd_seed (seed : MasterSeed) :
    (evalWithAnswerFn f (Seeded.keygen seed)).2.seed = seed := by
  simp only [Seeded.keygen, Seeded.keygenFromSeed, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

theorem eval_keygen_fst (seed : MasterSeed) :
    (evalWithAnswerFn f (Seeded.keygen seed)).1 =
      ⟨(evalWithAnswerFn f (Seeded.keygen seed)).2.root,
        (evalWithAnswerFn f (Seeded.keygen seed)).2.parameter⟩ := by
  simp only [Seeded.keygen, Seeded.keygenFromSeed, evalWithAnswerFn_bind, evalWithAnswerFn_pure]

/-- The top tree's root, from its levels, is the public root. -/
theorem levelNode_top (seed : MasterSeed) :
    levelNode (evalWithAnswerFn f (treeLevels (keyOf (evalWithAnswerFn f (Seeded.keygen seed)).2)
        topLayer rootTree : OracleComp HashSpec _)) (layerHeight topLayer) 0 =
      (evalWithAnswerFn f (Seeded.keygen seed)).2.root := by
  rw [levelNode_treeLevels f _ _ _ _ le_rfl 0 (by simp), eval_keygen_snd_root]
  simp only [keyOf, eval_keygen_snd_seed]

/-- **Key generation**: the crate's public key is FORS's, its secret key `SK.seed`. -/
theorem eval_keygen (seed : MasterSeed) :
    evalWithAnswerFn f (keygen seed : OracleComp HashSpec (PublicKey × MasterSeed)) =
      ((evalWithAnswerFn f (Seeded.keygen seed)).1, seed) := by
  simp only [keygen, keygenInternal, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_expandKey,
    levelNode_top, eval_keygen_fst]
  rfl

/-! ### A layer -/

theorem leafIndexAt_lt (index : Index) (lay : Layer) :
    (leafIndexAt index lay).val < 2 ^ layerHeight lay :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The crate's layer, on the honest value below it, signs as FORS's layer and gives the root of
its tree. -/
theorem eval_signLayer (sk : Seeded.SecretKey) (top : List (List Digest))
    (htop : top = evalWithAnswerFn f (treeLevels (keyOf sk) topLayer rootTree : OracleComp HashSpec _))
    (index : Index) (lay : Layer) :
    evalWithAnswerFn f (signLayer (keyOf sk) top index lay (belowValue f sk index lay) :
        OracleComp HashSpec (Option (LayerSignature lay × Digest))) =
      (evalWithAnswerFn f (Seeded.signLayer sk index lay :
          OracleComp HashSpec (Option (LayerSignature lay)))).map fun part =>
        (part, node f sk.parameter lay (treeIndexAt index lay) sk.seed (layerHeight lay) 0) := by
  simp only [signLayer, otsSign, Seeded.signLayer, Seeded.signLayerWith, evalWithAnswerFn_bind,
    rootPayload_belowValue, layerMessageValue]
  generalize hm : evalWithAnswerFn f (Seeded.layerMessage sk index lay : OracleComp HashSpec HashInput) = msg
  simp only [keyOf]
  cases evalWithAnswerFn f (Seeded.otsSign sk.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) sk.seed msg :
        OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) with
  | none => rfl
  | some pair =>
      obtain ⟨counter, values⟩ := pair
      have hL : ∀ L : List (List Digest), L = evalWithAnswerFn f
          (treeLevels (keyOf sk) lay (treeIndexAt index lay) : OracleComp HashSpec _) →
          some ((⟨counter, values, fun z => levelNode L z.val
              ((leafIndexAt index lay).val >>> z.val ^^^ 1)⟩ : LayerSignature lay),
            levelNode L (layerHeight lay) 0) =
          (some (counter, values)).map fun pair =>
            ((⟨pair.1, pair.2, evalWithAnswerFn f (Seeded.treePath sk.parameter lay
              (treeIndexAt index lay) sk.seed (leafIndexAt index lay) :
                OracleComp HashSpec (Fin (layerHeight lay) → Digest))⟩ : LayerSignature lay),
              node f sk.parameter lay (treeIndexAt index lay) sk.seed (layerHeight lay) 0) := by
        rintro L rfl
        simp only [Option.map_some]
        congr 2
        · congr 1
          funext z
          rw [eval_treePath, ite_eq_left_of_eq_true _ _ (eq_true (by rw [keptHeight_full]; exact z.isLt)),
            levelNode_treeLevels f _ _ _ _ z.isLt.le _
              (shiftRight_xor_lt (leafIndexAt_lt index lay) z.isLt), Nat.shiftRight_eq_div_pow]
          rfl
        · exact levelNode_treeLevels f _ _ _ _ le_rfl 0 (by simp)
      by_cases htl : lay = topLayer
      · subst htl
        simp only [ite_true, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        exact hL top (by rw [htop, treeIndexAt_top])
      · simp only [htl, ite_false, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
        exact hL _ rfl

@[simp] theorem keyOf_publicSeed (sk : Seeded.SecretKey) : (keyOf sk).publicSeed = sk.parameter := rfl
@[simp] theorem keyOf_secretSeed (sk : Seeded.SecretKey) : (keyOf sk).secretSeed = sk.seed := rfl
@[simp] theorem keyOf_secretPrfKey (sk : Seeded.SecretKey) : (keyOf sk).secretPrfKey = sk.prf := rfl

/-- The honest value below each layer, as `sequenceThread` reads its states. -/
noncomputable def layerState (sk : Seeded.SecretKey) (index : Index) (v : Nat) : Digest :=
  if h : v < numLayers then belowValue f sk index ⟨v, h⟩ else 0

theorem layerState_val (sk : Seeded.SecretKey) (index : Index) (lay : Layer) :
    layerState f sk index lay.val = belowValue f sk index lay := by
  simp only [layerState, dite_eq_left lay.isLt]

theorem layerState_bottom (sk : Seeded.SecretKey) (index : Index) :
    evalWithAnswerFn f (Seeded.forsKey sk.parameter index sk.seed : OracleComp HashSpec Digest) =
      layerState f sk index (numLayers - 1) := by
  rw [show numLayers - 1 = bottomLayer.val from rfl, layerState_val, belowValue,
    dite_eq_right (by change ¬(numLayers - 1 + 1 < numLayers); omega)]

theorem signLayer_next (sk : Seeded.SecretKey) (top : List (List Digest))
    (htop : top = evalWithAnswerFn f (treeLevels (keyOf sk) topLayer rootTree : OracleComp HashSpec _))
    (index : Index) (lay : Layer) (part : LayerSignature lay) (next : Digest) (hlay : lay.val ≠ 0)
    (h : evalWithAnswerFn f (signLayer (keyOf sk) top index lay (layerState f sk index lay.val) :
      OracleComp HashSpec (Option (LayerSignature lay × Digest))) = some (part, next)) :
    next = layerState f sk index (lay.val - 1) := by
  rw [layerState_val, eval_signLayer f sk top htop] at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨_, _, _, hnext⟩ := h
  have := belowValue_aboveLayer f sk index lay hlay
  rw [eval_treeRoot_full] at this
  rw [← hnext, ← this]
  simp only [layerState, aboveLayer, dite_eq_left (show lay.val - 1 < numLayers by omega)]

/-- The crate's layers, threaded from the FORS public key up, are FORS's layers' signatures. -/
theorem eval_signLayers (sk : Seeded.SecretKey) (top : List (List Digest))
    (htop : top = evalWithAnswerFn f (treeLevels (keyOf sk) topLayer rootTree : OracleComp HashSpec _))
    (index : Index) :
    evalWithAnswerFn f (sequenceThread (fun lay below => signLayer (keyOf sk) top index lay below)
        (evalWithAnswerFn f (Seeded.forsKey sk.parameter index sk.seed : OracleComp HashSpec Digest))
        : OracleComp HashSpec (Option ((lay : Layer) → LayerSignature lay))) =
      allSome fun lay => evalWithAnswerFn f (Seeded.signLayer sk index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) := by
  rw [layerState_bottom, eval_sequenceThread f (layerState f sk index)
    (fun lay below => signLayer (keyOf sk) top index lay below)
    (fun lay part next hlay h => signLayer_next f sk top htop index lay part next hlay h)]
  congr 1
  funext lay
  rw [layerState_val, eval_signLayer f sk top htop, Option.map_map]
  cases evalWithAnswerFn f (Seeded.signLayer sk index lay
    : OracleComp HashSpec (Option (LayerSignature lay))) <;> rfl

/-! ### Signing -/

theorem eval_signDigestLoop (sk : Seeded.SecretKey) (message : Message) (step : Randomness)
    (n : Nat) (start : Randomness) :
    evalWithAnswerFn f (Seeded.signDigestLoop sk message step (n + 1) start :
        OracleComp HashSpec (Option (Randomness × Index))) =
      some (start, blockIndex (evalWithAnswerFn f (messageDigestCall sk.parameter sk.root message
        start firstCall : OracleComp HashSpec HashOutput))) := by
  rw [Seeded.signDigestLoop, evalWithAnswerFn_bind]
  simp only [Seeded.signAttempt, evalWithAnswerFn_bind, landed_full, ite_true, evalWithAnswerFn_pure]

theorem digestAttemptLimit_succ : digestAttemptLimit = (digestAttemptLimit - 1) + 1 := by
  unfold digestAttemptLimit
  decide

/-- What FORS's signer gives on `f`: the randomizer, the digest, the FORS opening, the layers. -/
noncomputable def signValue (sk : Seeded.SecretKey) (message : Message) : Option Signature :=
  let randomness := truncateHash (f (randomizerHashInput sk.prf sk.parameter message))
  let digest := evalWithAnswerFn f (messageDigest sk.parameter sk.root message randomness :
    OracleComp HashSpec MessageDigest)
  (allSome fun lay => evalWithAnswerFn f (Seeded.signLayer sk (digestIndex digest) lay
    : OracleComp HashSpec (Option (LayerSignature lay)))).map fun layers =>
      ⟨randomness, evalWithAnswerFn f (Seeded.forsOpen sk.parameter (digestIndex digest)
        (digestLeaves digest) sk.seed : OracleComp HashSpec (FTree → TreeOpening)), layers⟩

theorem eval_seededSign (sk : Seeded.SecretKey) (message : Message) :
    evalWithAnswerFn f (Seeded.sign sk message : OracleComp HashSpec (Option Signature)) =
      signValue f sk message := by
  rw [Seeded.sign, evalWithAnswerFn_bind, evalWithAnswerFn_bind, digestAttemptLimit_succ,
    eval_signDigestLoop]
  simp only [evalWithAnswerFn_bind, eval_forsPublicKey_forsRecover]
  rw [Completeness.eval_signLayers f sk _ (landed_full _ _)]
  simp only [signValue, deriveRandomizer, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_oracleHash]
  cases allSome _ <;> rfl

/-- **The signer**: on every answer function the crate signs as FORS's signer with the key FORS's
key generation gives. -/
theorem eval_sign (seed : MasterSeed) (message : Message) :
    evalWithAnswerFn f (sign seed message : OracleComp HashSpec (Option Signature)) =
      evalWithAnswerFn f (Seeded.sign (evalWithAnswerFn f (Seeded.keygen seed)).2 message :
        OracleComp HashSpec (Option Signature)) := by
  rw [eval_seededSign]
  generalize hsk : (evalWithAnswerFn f (Seeded.keygen seed)).2 = sk
  have hroot := levelNode_top f seed
  rw [hsk] at hroot
  simp only [sign, signWithExpandedKey, keygenInternal, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
    eval_expandKey, hsk, hroot, prfMessage, eval_oracleHash, keyOf_publicSeed, keyOf_secretPrfKey,
    eval_forsOpen, keyOf_secretSeed]
  rw [eval_signLayers f sk _ rfl]
  simp only [signValue]
  cases allSome _ <;> rfl

end FORS.Crate
end

/-! ## Internalize -/
@[expose] public section

/-! Long adversarial hash inputs are simulated privately by the adversary. No honest party or
verifier queries an input longer than 2086 bytes, so the adversary can answer its long inputs from
a private cache. This file defines the internalized adversary, the run relation (`Block`) between
the original and the internalized executions with their short and total query counts, and shows
that the internalized game only queries short inputs. `Reduction/InternalizeGame` applies it to the
deterministic game. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Internalize

variable [Params]

open Completeness SeedCoupling Short

attribute [local instance] Classical.propDecidable

def LongQuery : OracleWorld.Domain → Prop
  | .inl _ => False
  | .inr input => ¬IsShort input

def ShortQuery : OracleWorld.Domain → Prop
  | .inl _ => False
  | .inr input => IsShort input

instance : DecidablePred LongQuery := fun input => by unfold LongQuery; split <;> infer_instance
instance : DecidablePred ShortQuery := fun input => by unfold ShortQuery; split <;> infer_instance

/-- Every hash query of a world computation is short. -/
def OnlyW {α : Type} (oa : OracleComp OracleWorld α) : Prop := oa.IsQueryBoundP LongQuery 0

theorem OnlyW.pure' {α : Type} (value : α) : OnlyW (pure value : OracleComp OracleWorld α) := trivial

theorem OnlyW.bind {α β : Type} {oa : OracleComp OracleWorld α}
    {next : α → OracleComp OracleWorld β}
    (h : OnlyW oa) (hnext : ∀ value, OnlyW (next value)) : OnlyW (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [OnlyW] using this

theorem OnlyW.map {α β : Type} {oa : OracleComp OracleWorld α} (f : α → β) (h : OnlyW oa) :
    OnlyW (f <$> oa) := by
  rw [OnlyW, isQueryBoundP_map_iff]
  exact h

theorem OnlyW.liftHash {α : Type} {oa : OracleComp HashSpec α} (h : Short.Only oa) :
    OnlyW (liftM oa : OracleComp OracleWorld α) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyW.pure' _
  | query_bind input next ih =>
      rw [Short.Only, isQueryBoundP_query_bind_iff] at h
      rw [liftM_bind]
      refine OnlyW.bind ?_ (fun answer => ih answer ?_)
      · change OnlyW (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _)
        rw [OnlyW, isQueryBoundP_query_iff]
        intro hlong
        rcases h.1 with hshort | hzero
        · exact absurd (Classical.not_not.mp hshort) hlong
        · omega
      · have hnext := h.2 answer
        split at hnext <;> simpa [Short.Only] using hnext

theorem OnlyW.liftProb {α : Type} (oa : ProbComp α) :
    OnlyW (liftM oa : OracleComp OracleWorld α) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyW.pure' _
  | query_bind input next ih =>
      rw [liftM_bind]
      refine OnlyW.bind ?_ ih
      change OnlyW (liftM (OracleWorld.query (.inl input)) : OracleComp OracleWorld _)
      rw [OnlyW, isQueryBoundP_query_iff]
      intro h
      exact h.elim

/-- Separate counts of short and long hash calls. -/
noncomputable def count2 {α : Type} (oa : OracleComp OracleWorld α) :
    OracleComp OracleWorld ((α × Nat) × Nat) :=
  Common.QueryCount.counted ShortQuery (Common.QueryCount.counted LongQuery oa)

theorem count2_pure {α : Type} (value : α) :
    count2 (pure value : OracleComp OracleWorld α) = pure ((value, 0), 0) := rfl

theorem count2_query_bind {α : Type} (input : OracleWorld.Domain)
    (next : OracleWorld.Range input → OracleComp OracleWorld α) :
    count2 (liftM (OracleWorld.query input) >>= next) = (do
      let answer ← liftM (OracleWorld.query input)
      let result ← count2 (next answer)
      pure ((result.1.1, (if LongQuery input then 1 else 0) + result.1.2),
        (if ShortQuery input then 1 else 0) + result.2)) := by
  simp only [count2, Common.QueryCount.counted_bind, Common.QueryCount.counted_pure, bind_assoc,
    pure_bind, Nat.add_zero]
  rfl

theorem bind_map_congr' {α β β' γ : Type} (x : ProbComp α) (f : α → β) (g : α → β')
    (k₁ : β → ProbComp γ) (k₂ : β' → ProbComp γ) (h : ∀ a, k₁ (f a) = k₂ (g a)) :
    (f <$> x) >>= k₁ = (g <$> x) >>= k₂ := by
  rw [bind_map_left, bind_map_left]
  exact bind_congr h

/-- Overlay the short entries of one cache on the long entries of another. -/
def merge (short long : QueryCache HashSpec) : QueryCache HashSpec :=
  QueryCache.ofFn fun input => if IsShort input then short input else long input

theorem merge_cacheQuery_short (short long : QueryCache HashSpec) {input : HashInput}
    (hinput : IsShort input) (answer : HashOutput) :
    (merge short long).cacheQuery input answer = merge (short.cacheQuery input answer) long := by
  refine QueryCache.ext fun query => ?_
  by_cases hq : query = input
  · subst query
    simp [merge, hinput, QueryCache.cacheQuery_self]
  · simp only [merge, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hq]

theorem merge_cacheQuery_long (short long : QueryCache HashSpec) {input : HashInput}
    (hinput : ¬IsShort input) (answer : HashOutput) :
    (merge short long).cacheQuery input answer = merge short (long.cacheQuery input answer) := by
  refine QueryCache.ext fun query => ?_
  by_cases hq : query = input
  · subst query
    simp [merge, hinput, QueryCache.cacheQuery_self]
  · simp only [merge, QueryCache.ofFn_apply, QueryCache.cacheQuery_of_ne _ _ hq]

/-- A short-only world computation sees only the short part of the cache and leaves the long
part unchanged. -/
theorem run_count2_short {α : Type} (oa : OracleComp OracleWorld α) (h : OnlyW oa)
    (short long : QueryCache HashSpec) :
    (simulateQ romImpl (count2 oa)).run (merge short long) =
      (fun result => (((result.1.1, 0), result.1.2), merge result.2 long)) <$>
        (simulateQ romImpl (countHashQueries oa)).run short := by
  induction oa using OracleComp.inductionOn generalizing short with
  | pure value => simp [count2_pure, countHashQueries]; rfl
  | query_bind input next ih =>
      rw [OnlyW, isQueryBoundP_query_bind_iff] at h
      rw [count2_query_bind, countHashQueries_query_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
        StateT.run_pure, map_bind, map_pure]
      cases input with
      | inl draw =>
          have hnext : ∀ answer, OnlyW (next answer) := fun answer => by
            simpa [OnlyW, LongQuery] using h.2 answer
          change ((fun answer => (answer, merge short long)) <$>
              (liftM (unifSpec.query draw) : ProbComp _)) >>= _ =
            ((fun answer => (answer, short)) <$> (liftM (unifSpec.query draw) : ProbComp _)) >>= _
          refine bind_map_congr' _ _ _ _ _ (fun answer => ?_)
          dsimp only
          rw [ih answer (hnext answer) short]
          simp [LongQuery, ShortQuery]
      | inr bytes =>
          have hshort : IsShort bytes := by
            rcases h.1 with hnot | hzero
            · simpa [LongQuery] using hnot
            · omega
          have hnext : ∀ answer, OnlyW (next answer) := fun answer => by
            simpa [OnlyW, LongQuery, hshort] using h.2 answer
          change (randomOracle (spec := HashSpec) bytes).run (merge short long) >>= _ =
            (randomOracle (spec := HashSpec) bytes).run short >>= _
          have hlookup : merge short long bytes = short bytes := by simp [merge, hshort]
          cases hc : short bytes with
          | some answer =>
              rw [QueryImpl.withCaching_run_some _ (hlookup.trans hc),
                QueryImpl.withCaching_run_some _ hc, pure_bind, pure_bind,
                ih answer (hnext answer) short]
              simp [LongQuery, ShortQuery, hshort]
          | none =>
              rw [QueryImpl.withCaching_run_none _ (hlookup.trans hc),
                QueryImpl.withCaching_run_none _ hc]
              refine bind_map_congr' _ _ _ _ _ (fun answer => ?_)
              dsimp only
              rw [merge_cacheQuery_short short long hshort,
                ih answer (hnext answer) (short.cacheQuery bytes answer)]
              simp [LongQuery, ShortQuery, hshort]

/-! ### Short counts and the generic run relation -/

noncomputable def countShort {α : Type} (oa : OracleComp OracleWorld α) :
    OracleComp OracleWorld (α × Nat) :=
  Common.QueryCount.counted ShortQuery oa

theorem countShort_eq_count2 {α : Type} (oa : OracleComp OracleWorld α) :
    countShort oa = (fun result => (result.1.1, result.2)) <$> count2 oa := by
  induction oa using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [countShort, Common.QueryCount.counted_query_bind, count2_query_bind]
      simp only [map_bind, map_pure]
      refine bind_congr (fun answer => ?_)
      have hih := ih answer
      rw [countShort] at hih
      rw [hih, bind_map_left]

noncomputable def leftRun {α : Type} (oa : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    ProbComp ((α × Nat) × QueryCache HashSpec) :=
  (simulateQ romImpl (countShort oa)).run cache

noncomputable def rightRun {α : Type} (oa : OracleComp OracleWorld α) (cache : QueryCache HashSpec) :
    ProbComp ((α × Nat) × QueryCache HashSpec) :=
  (simulateQ romImpl (countHashQueries oa)).run cache

theorem leftRun_bind {α β : Type} (oa : OracleComp OracleWorld α) (next : α → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) :
    leftRun (oa >>= next) cache = leftRun oa cache >>= fun first =>
      (fun second => ((second.1.1, first.1.2 + second.1.2), second.2)) <$>
        leftRun (next first.1.1) first.2 := by
  simp only [leftRun, countShort, Common.QueryCount.counted_bind, simulateQ_bind,
    StateT.run_bind, bind_pure_comp, simulateQ_map, StateT.run_map]

theorem rightRun_bind {α β : Type} (oa : OracleComp OracleWorld α) (next : α → OracleComp OracleWorld β)
    (cache : QueryCache HashSpec) :
    rightRun (oa >>= next) cache = rightRun oa cache >>= fun first =>
      (fun second => ((second.1.1, first.1.2 + second.1.2), second.2)) <$>
        rightRun (next first.1.1) first.2 := by
  simp only [rightRun, countHashQueries, Common.QueryCount.counted_bind, simulateQ_bind,
    StateT.run_bind, bind_pure_comp, simulateQ_map, StateT.run_map]

theorem leftRun_map {α β : Type} (f : α → β) (oa : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) :
    leftRun (f <$> oa) cache = (fun result => ((f result.1.1, result.1.2), result.2)) <$>
      leftRun oa cache := by
  simp only [leftRun, countShort, Common.QueryCount.counted_map, simulateQ_map, StateT.run_map]

theorem rightRun_map {α β : Type} (f : α → β) (oa : OracleComp OracleWorld α)
    (cache : QueryCache HashSpec) :
    rightRun (f <$> oa) cache = (fun result => ((f result.1.1, result.1.2), result.2)) <$>
      rightRun oa cache := by
  simp only [rightRun, countHashQueries, Common.QueryCount.counted_map, simulateQ_map,
    StateT.run_map]

theorem leftRun_short {α : Type} (oa : OracleComp OracleWorld α) (h : OnlyW oa)
    (short long : QueryCache HashSpec) :
    leftRun oa (merge short long) =
      (fun result => (result.1, merge result.2 long)) <$> rightRun oa short := by
  rw [leftRun, countShort_eq_count2, simulateQ_map, StateT.run_map, run_count2_short oa h,
    rightRun, Functor.map_map]

/-- Relating two computations through a shared distributional quotient. -/
theorem evalDist_bind_rel {X Y Z W : Type} (x : ProbComp X) (y : ProbComp Y)
    (F : X → W) (G : Y → W) (hxy : (F <$> x) =ᵈ (G <$> y))
    (f : X → ProbComp Z) (g : Y → ProbComp Z) (k : W → ProbComp Z)
    (hf : ∀ r, f r =ᵈ k (F r)) (hg : ∀ r, g r =ᵈ k (G r)) :
    (x >>= f) =ᵈ (y >>= g) := by
  calc (x >>= f) =ᵈ (x >>= fun r => k (F r)) := EvalDistEq.bind_right x hf
    _ = ((F <$> x) >>= k) := by rw [bind_map_left]
    _ =ᵈ ((G <$> y) >>= k) := hxy.bind_left k
    _ = (y >>= fun r => k (G r)) := by rw [bind_map_left]
    _ =ᵈ (y >>= g) := (EvalDistEq.bind_right y hg).symm

theorem evalDist_map_congr_of_evalDist_eq {X W : Type} (x y : ProbComp X) (h : x =ᵈ y)
    (f g : X → W) (hfg : ∀ a, f a = g a) : (f <$> x) =ᵈ (g <$> y) := by
  rw [funext hfg]
  exact h.map g

theorem evalDist_map_rel {X Y V W : Type} (x : ProbComp X) (y : ProbComp Y) (vX : X → V)
    (vY : Y → V) (h : (vX <$> x) =ᵈ (vY <$> y)) (c : V → W) (f : X → W) (g : Y → W)
    (hf : ∀ a, f a = c (vX a)) (hg : ∀ b, g b = c (vY b)) : (f <$> x) =ᵈ (g <$> y) := by
  rw [funext hf, funext hg]
  simpa only [Functor.map_map, Function.comp_def] using h.map c

/-! ### The internalized adversary -/

abbrev AdvSpec := OracleWorld + SigningSpec

noncomputable def liftWorldImpl : QueryImpl OracleWorld (OracleComp AdvSpec) :=
  fun t => liftM (AdvSpec.query (Sum.inl t))

/-- Embed a world computation as the left component of the adversary's interface. -/
noncomputable def liftWorld {α : Type} (x : OracleComp OracleWorld α) : OracleComp AdvSpec α :=
  simulateQ liftWorldImpl x

/-- A private lazy table answers long inputs from the adversary's own randomness. -/
noncomputable def privateRead (input : HashInput) :
    StateT (QueryCache HashSpec) (OracleComp AdvSpec) HashOutput := fun cache =>
  match cache input with
  | some answer => pure (answer, cache)
  | none => (fun answer => (answer, cache.cacheQuery input answer)) <$>
      liftWorld (liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp OracleWorld HashOutput)

/-- Forward a query unchanged, keeping the private table. -/
noncomputable def forward (input : AdvSpec.Domain) :
    StateT (QueryCache HashSpec) (OracleComp AdvSpec) (AdvSpec.Range input) := fun cache =>
  (fun answer => (answer, cache)) <$> (liftM (AdvSpec.query input) : OracleComp AdvSpec _)

noncomputable def internalImpl :
    QueryImpl AdvSpec (StateT (QueryCache HashSpec) (OracleComp AdvSpec))
  | .inl (.inl draw) => forward (.inl (.inl draw))
  | .inl (.inr input) => if IsShort input then forward (.inl (.inr input)) else privateRead input
  | .inr message => forward (.inr message)

/-- The adversary with every long hash input answered privately. -/
noncomputable def internalize (adversary : Adversary) : Adversary :=
  ⟨fun publicKey => (simulateQ internalImpl (adversary.main publicKey)).run' ∅⟩

/-- Left result: output, log, short count, cache. Right result: the same with the private table
merged back into the shared cache. -/
def leftView {β : Type} (result : ((β × QueryLog SigningSpec) × Nat) × QueryCache HashSpec) :
    (β × QueryLog SigningSpec) × Nat × QueryCache HashSpec :=
  (result.1.1, result.1.2, result.2)

def rightView {β : Type}
    (result : (((β × QueryCache HashSpec) × QueryLog SigningSpec) × Nat) × QueryCache HashSpec) :
    (β × QueryLog SigningSpec) × Nat × QueryCache HashSpec :=
  ((result.1.1.1.1, result.1.1.2), result.1.2, merge result.2 result.1.1.1.2)

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit Seeded.finishSign
  FORS.Seeded.signAttempt

theorem OnlyW.queryShort {input : HashInput} (h : IsShort input) :
    OnlyW (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) := by
  rw [OnlyW, isQueryBoundP_query_iff]
  intro hlong
  exact absurd h hlong

theorem OnlyW.queryDraw (draw : unifSpec.Domain) :
    OnlyW (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _) := by
  rw [OnlyW, isQueryBoundP_query_iff]
  intro h
  exact h.elim

theorem OnlyW.writerLift {α : Type} {oa : OracleComp OracleWorld α} (h : OnlyW oa) :
    OnlyW (liftM oa : WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) α).run := by
  rw [WriterT.run_liftM]
  exact OnlyW.map _ h

theorem run_simulateQ_ofLift_writer {α : Type} (x : OracleComp OracleWorld α) :
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld))) x).run =
      (fun value => (value, ∅)) <$> x := by
  induction x using OracleComp.inductionOn with
  | pure value => simp
  | query_bind input next ih =>
      rw [simulateQ_bind, WriterT.run_bind, simulateQ_spec_query, QueryImpl.ofLift_apply]
      change (liftM (liftM (OracleWorld.query input) : OracleComp OracleWorld _) :
        WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run >>= _ = _
      rw [WriterT.run_liftM, bind_map_left, map_bind]
      refine bind_congr (fun answer => ?_)
      dsimp only
      rw [ih answer]
      simp

theorem rightRun_liftProb {α : Type} (p : ProbComp α) (cache : QueryCache HashSpec) :
    rightRun (liftM p : OracleComp OracleWorld α) cache = (fun value => ((value, 0), cache)) <$> p := by
  rw [rightRun, countHashQueries_lift_prob, simulateQ_map, StateT.run_map, run_lift_prob,
    Functor.map_map]

theorem leftRun_longQuery {input : HashInput} (h : ¬IsShort input) (cache : QueryCache HashSpec) :
    leftRun (liftM (OracleWorld.query (.inr input))) cache =
      (fun result => ((result.1, 0), result.2)) <$> (randomOracle (spec := HashSpec) input).run cache := by
  rw [leftRun, countShort, Common.QueryCount.counted_query, simulateQ_map, simulateQ_spec_query,
    StateT.run_map]
  simp only [ShortQuery, h, ↓reduceIte]
  rfl

/-! ### Verification and the split-count run -/

/-- The verifier and the final transcript test. -/
noncomputable def verifyPart (publicKey : PublicKey)
    (output : Forgery × QueryLog SigningSpec) : OracleComp OracleWorld Bool := do
  let verified ← liftM (Concrete.verify publicKey output.1.message output.1.signature :
    OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid output.2 ∧ ¬SigningTranscript.Contains output.2 output.1) &&
    verified

theorem OnlyW.verifyPart (publicKey : PublicKey) (output : Forgery × QueryLog SigningSpec) :
    OnlyW (verifyPart publicKey output) :=
  OnlyW.bind (OnlyW.liftHash (Short.Only.verify _ _ _)) (fun _ => OnlyW.pure' _)

theorem merge_empty : merge ∅ ∅ = (∅ : QueryCache HashSpec) := by
  refine QueryCache.ext fun input => ?_
  simp [merge]

end FORS.Security.Internalize

namespace FORS.Security.Internalize

variable [Params]
open Completeness SeedCoupling Short

attribute [local irreducible] count2 leftRun rightRun sampleMasterSeed

/-! ### The internalized game only queries short inputs -/

def LongAdv : AdvSpec.Domain → Prop
  | .inl (.inr input) => ¬IsShort input
  | _ => False

instance : DecidablePred LongAdv := fun input => by unfold LongAdv; split <;> infer_instance

def OnlyAdv {β : Type} (M : OracleComp AdvSpec β) : Prop := M.IsQueryBoundP LongAdv 0

theorem OnlyAdv.bind {α β : Type} {oa : OracleComp AdvSpec α} {next : α → OracleComp AdvSpec β}
    (h : OnlyAdv oa) (hnext : ∀ value, OnlyAdv (next value)) : OnlyAdv (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [OnlyAdv] using this

theorem OnlyAdv.map {α β : Type} {oa : OracleComp AdvSpec α} (f : α → β) (h : OnlyAdv oa) :
    OnlyAdv (f <$> oa) := by
  rw [OnlyAdv, isQueryBoundP_map_iff]
  exact h

theorem OnlyAdv.query {input : AdvSpec.Domain} (h : ¬LongAdv input) :
    OnlyAdv (liftM (AdvSpec.query input) : OracleComp AdvSpec _) := by
  rw [OnlyAdv, isQueryBoundP_query_iff]
  intro hlong
  exact absurd hlong h

theorem OnlyAdv.ofLiftWorld {α : Type} (x : OracleComp OracleWorld α) (h : OnlyW x) :
    OnlyAdv (liftWorld x) := by
  induction x using OracleComp.inductionOn with
  | pure value => simp [OnlyAdv, liftWorld]
  | query_bind input next ih =>
      rw [OnlyW, isQueryBoundP_query_bind_iff] at h
      rw [liftWorld, simulateQ_bind, simulateQ_spec_query]
      refine OnlyAdv.bind (OnlyAdv.query ?_) (fun answer => ih answer ?_)
      · rcases input with draw | bytes
        · simp [LongAdv]
        · rcases h.1 with hnot | hzero
          · simpa [LongAdv, LongQuery] using hnot
          · omega
      · have := h.2 answer
        split at this <;> simpa [OnlyW] using this

theorem OnlyAdv.liftWorldProb {α : Type} (p : ProbComp α) :
    OnlyAdv (liftWorld (liftM p : OracleComp OracleWorld α)) :=
  OnlyAdv.ofLiftWorld _ (OnlyW.liftProb p)

theorem OnlyAdv.internal {β : Type} (M : OracleComp AdvSpec β) (cache : QueryCache HashSpec) :
    OnlyAdv ((simulateQ internalImpl M).run cache) := by
  induction M using OracleComp.inductionOn generalizing cache with
  | pure value => simp [OnlyAdv]
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      refine OnlyAdv.bind ?_ (fun result => ih result.1 result.2)
      rcases input with (draw | bytes) | message
      · exact OnlyAdv.map _ (OnlyAdv.query (by simp [LongAdv]))
      · by_cases h : IsShort bytes
        · simp only [internalImpl, h, ↓reduceIte]
          exact OnlyAdv.map _ (OnlyAdv.query (by simp [LongAdv, h]))
        · simp only [internalImpl, h, ↓reduceIte, StateT.run, privateRead]
          split
          · simp [OnlyAdv]
          · exact OnlyAdv.map _ (OnlyAdv.liftWorldProb _)
      · exact OnlyAdv.map _ (OnlyAdv.query (by simp [LongAdv]))

end FORS.Security.Internalize
end

/-! ## Eager oracle -/
@[expose] public section

/-! A computation whose hash queries are all short sees the lazy random oracle exactly as a
uniformly sampled table on the finite set of short inputs. Private draws stay private draws. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Eager

variable [Params]

open Completeness Internalize Short

attribute [local instance] Classical.propDecidable

abbrev ShortIn := {input : HashInput // IsShort input}

instance : Finite ShortIn := (List.finite_length_le UInt8 bound).to_subtype

noncomputable instance : Fintype ShortIn := Fintype.ofFinite _

noncomputable instance : DecidableEq ShortIn := Classical.decEq _

abbrev Table := ShortIn → HashOutput

noncomputable instance : SampleableType Table := SampleableType.ofFintype Table

/-- Cached answers take priority; short inputs fall back to the sampled table. -/
noncomputable def extend (cache : QueryCache HashSpec) (table : Table) : HashInput → HashOutput :=
  fun input => (cache input).getD (if h : IsShort input then table ⟨input, h⟩ else 0)

/-- Private draws are forwarded; hash queries read a fixed answer function. -/
noncomputable def fixedRom (answers : HashInput → HashOutput) : QueryImpl OracleWorld ProbComp
  | .inl draw => liftM (unifSpec.query draw)
  | .inr input => pure (answers input)

theorem extend_cacheQuery (cache : QueryCache HashSpec) (table : Table) {input : HashInput}
    (h : IsShort input) (hnone : cache input = none) (answer : HashOutput) :
    extend (cache.cacheQuery input answer) table =
      extend cache (Function.update table ⟨input, h⟩ answer) := by
  funext query
  by_cases hq : query = input
  · subst query
    simp [extend, h, QueryCache.cacheQuery_self, hnone]
  · simp only [extend, QueryCache.cacheQuery_of_ne _ _ hq]
    split
    · rename_i hshort
      rw [Function.update_of_ne (fun heq => hq (congrArg Subtype.val heq))]
    · rfl

theorem evalDist_map_bind' {α β γ : Type} (x : ProbComp α) (f : α → β) (g : β → ProbComp γ) :
    ((f <$> x) >>= g) =ᵈ (x >>= fun a => g (f a)) := by
  rw [bind_map_left]

/-- Lazy sampling equals eager table sampling, from any cache. -/
theorem evalDist_romImpl_eq_table {α : Type} (oa : OracleComp OracleWorld α) (h : OnlyW oa)
    (cache : QueryCache HashSpec) :
    ((simulateQ romImpl oa).run' cache) =ᵈ (do let table ← $ᵗ Table; simulateQ (fixedRom (extend cache table)) oa) := by
  induction oa using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | query_bind input next ih =>
      rw [OnlyW, isQueryBoundP_query_bind_iff] at h
      have hnext : ∀ answer, OnlyW (next answer) := fun answer => by
        have := h.2 answer
        split at this <;> simpa [OnlyW] using this
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
      simp only [simulateQ_bind, simulateQ_spec_query]
      cases input with
      | inl draw =>
          refine (evalDist_map_bind' (liftM (unifSpec.query draw) : ProbComp _)
            (fun answer => (answer, cache)) _).trans ?_
          refine EvalDistEq.trans (my := (liftM (unifSpec.query draw) : ProbComp _) >>= fun answer =>
            ($ᵗ Table) >>= fun table => simulateQ (fixedRom (extend cache table)) (next answer)) ?_ ?_
          · refine EvalDistEq.bind_right _ (fun answer => ?_)
            rw [← StateT.run'_eq]
            exact ih answer (hnext answer) cache
          · exact OracleComp.EvalDistEq.bind_bind_swap _ _ _
      | inr bytes =>
          have hshort : IsShort bytes := by
            rcases h.1 with hnot | hzero
            · simpa [LongQuery] using hnot
            · omega
          change (randomOracle (spec := HashSpec) bytes).run cache >>= _ =ᵈ _
          have hfixed : ∀ table : Table,
              (fixedRom (extend cache table) (.inr bytes) >>= fun answer =>
                simulateQ (fixedRom (extend cache table)) (next answer)) =
              simulateQ (fixedRom (extend cache table)) (next (extend cache table bytes)) := by
            intro table
            simp [fixedRom]
          simp_rw [hfixed]
          cases hc : cache bytes with
          | some answer =>
              rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
              have hext : ∀ table, extend cache table bytes = answer := fun table => by
                simp [extend, hc]
              simp_rw [hext]
              rw [← StateT.run'_eq]
              exact ih answer (hnext answer) cache
          | none =>
              rw [QueryImpl.withCaching_run_none _ hc]
              refine (evalDist_map_bind' (uniformSampleImpl (spec := HashSpec) bytes)
                (fun answer => (answer, cache.cacheQuery bytes answer)) _).trans ?_
              let ψ : Table → ProbComp α := fun table =>
                simulateQ (fixedRom (extend cache table)) (next (extend cache table bytes))
              have hupdate : ∀ (answer : HashOutput) (table : Table),
                  simulateQ (fixedRom (extend (cache.cacheQuery bytes answer) table)) (next answer) =
                    ψ (Function.update table ⟨bytes, hshort⟩ answer) := by
                intro answer table
                simp only [ψ, extend_cacheQuery cache table hshort hc answer]
                congr 2
                simp [extend, hc, hshort]
              refine EvalDistEq.trans (my := (uniformSampleImpl (spec := HashSpec) bytes : ProbComp HashOutput) >>=
                fun answer => ($ᵗ Table) >>= fun table => ψ (Function.update table ⟨bytes, hshort⟩ answer)) ?_ ?_
              · refine EvalDistEq.bind_right _ (fun answer => ?_)
                rw [← StateT.run'_eq]
                refine (ih answer (hnext answer) (cache.cacheQuery bytes answer)).trans ?_
                simp only [hupdate, EvalDistEq.refl]
              · change ($ᵗ HashOutput : ProbComp HashOutput) >>= (fun answer =>
                  ($ᵗ Table) >>= fun table => ψ (Function.update table ⟨bytes, hshort⟩ answer)) =ᵈ
                    ($ᵗ Table) >>= ψ
                have hassoc : (($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer =>
                      ($ᵗ Table) >>= fun table => ψ (Function.update table ⟨bytes, hshort⟩ answer)) =
                    (($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer => ($ᵗ Table) >>=
                      fun table => pure (Function.update table ⟨bytes, hshort⟩ answer)) >>= ψ := by
                  simp only [bind_assoc, pure_bind]
                rw [hassoc]
                exact (uniformSample_bind_update_evalDistEq (D := ShortIn) (R := HashOutput)
                  ⟨bytes, hshort⟩).bind_left ψ

end FORS.Security.Eager
end

/-! ## Memo -/
@[expose] public section

section

/-! Adversaries that never request a signature on the same message twice stay so when their long
hash inputs are internalized. -/

open OracleComp OracleSpec

namespace FORS.Security.ForsPotential

variable [Params]

open Internalize Short

theorem noRepeat_map {α β : Type} (g : α → β) :
    ∀ (M : OracleComp AdvSpec α) (S : List Message), NoRepeat M S → NoRepeat (g <$> M) S := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure a => intro S _; exact trivial
  | query_bind t next ih =>
      intro S h
      rw [map_bind]
      rcases t with t | m
      · exact fun v => ih v S (h v)
      · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩

theorem noRepeat_liftWorld_bind {α β : Type} :
    ∀ (x : OracleComp OracleWorld α) (k : α → OracleComp AdvSpec β) (S : List Message),
      (∀ a, NoRepeat (k a) S) → NoRepeat (liftWorld x >>= k) S := by
  intro x
  induction x using OracleComp.inductionOn with
  | pure a =>
      intro k S h
      simp only [liftWorld, simulateQ_pure, pure_bind]
      exact h a
  | query_bind t next ih =>
      intro k S h
      simp only [liftWorld, simulateQ_bind, simulateQ_spec_query, bind_assoc]
      exact fun v => ih v k S h

theorem noRepeat_map_liftWorld_bind {α β γ : Type} (f : α → β) (x : OracleComp OracleWorld α)
    (k : β → OracleComp AdvSpec γ) (S : List Message) (h : ∀ a, NoRepeat (k (f a)) S) :
    NoRepeat ((f <$> liftWorld x) >>= k) S := by
  rw [bind_map_left]
  exact noRepeat_liftWorld_bind x _ S h

theorem noRepeat_internalize {α : Type} :
    ∀ (M : OracleComp AdvSpec α) (S : List Message) (cache : QueryCache HashSpec),
      NoRepeat M S → NoRepeat ((simulateQ internalImpl M).run cache) S := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure a =>
      intro S cache _
      simp only [simulateQ_pure, StateT.run_pure]
      exact trivial
  | query_bind t next ih =>
      intro S cache h
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rcases t with (draw | input) | m
      · change NoRepeat ((forward (.inl (.inl draw))).run cache >>= _) S
        simp only [forward, StateT.run, bind_map_left]
        exact fun v => ih v S cache (h v)
      · change NoRepeat ((if IsShort input then forward (.inl (.inr input)) else privateRead input).run cache >>= _) S
        split_ifs with hs
        · simp only [forward, StateT.run, bind_map_left]
          exact fun v => ih v S cache (h v)
        · simp only [privateRead, StateT.run]
          cases hc : cache input with
          | some answer =>
              exact ih answer S cache (h answer)
          | none =>
              exact noRepeat_map_liftWorld_bind _ _ _ S fun v => ih v S _ (h v)
      · change NoRepeat ((forward (.inr m)).run cache >>= _) S
        simp only [forward, StateT.run, bind_map_left]
        exact ⟨h.1, fun r => ih r _ cache (h.2 r)⟩

theorem noRepeat_internalize_adversary (adversary : Adversary) (h : adversary.NoRepeat) :
    (internalize adversary).NoRepeat := by
  intro pk
  exact noRepeat_map _ _ [] (noRepeat_internalize _ [] ∅ (h pk))

end FORS.Security.ForsPotential

end

section

/-! The memoizing adversary: it answers a repeated signing request from its own record of earlier
answers and forwards everything else unchanged. It never repeats a request, and memoizing
commutes with internalizing long hash inputs. -/

open OracleComp OracleSpec

namespace FORS.Security.Memo

variable [Params]

open Internalize Short ForsPotential

attribute [local instance] Classical.propDecidable

/-- The answers recorded so far, by message. -/
abbrev Record := Message → Option (Option Signature)

def emptyRecord : Record := fun _ => none

noncomputable def memoImpl : QueryImpl AdvSpec (StateT Record (OracleComp AdvSpec))
  | .inl t => fun record =>
      (fun answer => (answer, record)) <$> (liftM (AdvSpec.query (.inl t)) : OracleComp AdvSpec _)
  | .inr m => fun record =>
      match record m with
      | some signature => pure (signature, record)
      | none => (fun signature => (signature, Function.update record m (some signature))) <$>
          (liftM (AdvSpec.query (.inr m)) : OracleComp AdvSpec _)

/-- The adversary that answers repeated signing requests from its own record. -/
noncomputable def memoAdv (adversary : Adversary) : Adversary :=
  ⟨fun publicKey => (simulateQ memoImpl (adversary.main publicKey)).run' emptyRecord⟩

theorem memoImpl_world (t : OracleWorld.Domain) (record : Record) :
    (memoImpl (.inl t)).run record =
      (fun answer => (answer, record)) <$> (liftM (AdvSpec.query (.inl t)) : OracleComp AdvSpec _) := rfl

theorem memoImpl_sign_some (m : Message) (record : Record) (signature : Option Signature)
    (h : record m = some signature) :
    (memoImpl (.inr m)).run record = pure (signature, record) := by
  change (match record m with
      | some signature => pure (signature, record)
      | none => (fun signature => (signature, Function.update record m (some signature))) <$>
          (liftM (AdvSpec.query (.inr m)) : OracleComp AdvSpec _)) = _
  rw [h]

theorem memoImpl_sign_none (m : Message) (record : Record) (h : record m = none) :
    (memoImpl (.inr m)).run record =
      (fun signature => (signature, Function.update record m (some signature))) <$>
        (liftM (AdvSpec.query (.inr m)) : OracleComp AdvSpec _) := by
  change (match record m with
      | some signature => pure (signature, record)
      | none => (fun signature => (signature, Function.update record m (some signature))) <$>
          (liftM (AdvSpec.query (.inr m)) : OracleComp AdvSpec _)) = _
  rw [h]

theorem noRepeat_memo {α : Type} :
    ∀ (M : OracleComp AdvSpec α) (record : Record) (S : List Message),
      (∀ m, m ∈ S ↔ (record m).isSome) → NoRepeat ((simulateQ memoImpl M).run record) S := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure _ => intro record S _; exact trivial
  | query_bind t next ih =>
      intro record S hinv
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rcases t with t | m
      · rw [memoImpl_world, bind_map_left]
        exact fun v => ih v record S hinv
      · cases hm : record m with
        | some signature =>
            rw [memoImpl_sign_some m record signature hm, pure_bind]
            exact ih signature record S hinv
        | none =>
            rw [memoImpl_sign_none m record hm, bind_map_left]
            refine ⟨fun hmem => ?_, fun r => ih r _ _ fun m' => ?_⟩
            · have := (hinv m).1 hmem
              rw [hm] at this
              exact absurd this (by simp)
            · rw [List.mem_append, List.mem_singleton, hinv m']
              by_cases heq : m' = m
              · subst heq
                simp
              · simp [heq]

/-- **The memoizing adversary never repeats a signing request.** -/
theorem memoAdv_noRepeat (adversary : Adversary) : (memoAdv adversary).NoRepeat := by
  intro pk
  change NoRepeat ((simulateQ memoImpl (adversary.main pk)).run' emptyRecord) []
  rw [StateT.run'_eq]
  exact noRepeat_map _ _ [] (noRepeat_memo _ emptyRecord [] (fun m => by simp [emptyRecord]))

/-! ### Memoizing commutes with internalizing -/

theorem memo_run_query_bind {β : Type} (t : AdvSpec.Domain) (k : AdvSpec.Range t → OracleComp AdvSpec β)
    (record : Record) :
    (simulateQ memoImpl ((liftM (AdvSpec.query t) : OracleComp AdvSpec _) >>= k)).run record =
      (memoImpl t).run record >>= fun p => (simulateQ memoImpl (k p.1)).run p.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

theorem internal_run_query_bind {β : Type} (t : AdvSpec.Domain) (k : AdvSpec.Range t → OracleComp AdvSpec β)
    (cache : QueryCache HashSpec) :
    (simulateQ internalImpl ((liftM (AdvSpec.query t) : OracleComp AdvSpec _) >>= k)).run cache =
      (internalImpl t).run cache >>= fun p => (simulateQ internalImpl (k p.1)).run p.2 := by
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

theorem memo_liftWorld {α : Type} (x : OracleComp OracleWorld α) (record : Record) :
    (simulateQ memoImpl (liftWorld x)).run record = (fun a => (a, record)) <$> liftWorld x := by
  induction x using OracleComp.inductionOn with
  | pure a => simp [liftWorld]
  | query_bind t next ih =>
      have hlift : liftWorld ((liftM (OracleWorld.query t) : OracleComp OracleWorld _) >>= next) =
          (liftM (AdvSpec.query (.inl t)) : OracleComp AdvSpec _) >>= fun a => liftWorld (next a) := by
        rw [liftWorld, simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hlift, memo_run_query_bind, memoImpl_world, bind_map_left, map_bind]
      exact bind_congr fun v => ih v

theorem memo_privateRead (bytes : HashInput) (cache : QueryCache HashSpec) (record : Record) :
    (simulateQ memoImpl ((privateRead bytes).run cache)).run record =
      (fun p => (p, record)) <$> (privateRead bytes).run cache := by
  change (simulateQ memoImpl (privateRead bytes cache)).run record = _ <$> privateRead bytes cache
  unfold privateRead
  split
  · simp
  · rw [simulateQ_map, StateT.run_map, memo_liftWorld, Functor.map_map, Functor.map_map]

theorem internal_forward_run (t : AdvSpec.Domain) (h : internalImpl t = forward t)
    (cache : QueryCache HashSpec) :
    (internalImpl t).run cache =
      (fun a => (a, cache)) <$> (liftM (AdvSpec.query t) : OracleComp AdvSpec _) := by
  rw [h]
  rfl

theorem internal_memo_comm {α : Type} :
    ∀ (M : OracleComp AdvSpec α) (record : Record) (cache : QueryCache HashSpec),
      (simulateQ internalImpl ((simulateQ memoImpl M).run record)).run cache =
        (fun p => ((p.1.1, p.2), p.1.2)) <$>
          (simulateQ memoImpl ((simulateQ internalImpl M).run cache)).run record := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure a => intro record cache; simp
  | query_bind t next ih =>
      intro record cache
      rw [memo_run_query_bind, internal_run_query_bind]
      rcases t with (draw | bytes) | m
      · rw [memoImpl_world, bind_map_left, internal_run_query_bind,
          internal_forward_run _ rfl, bind_map_left, bind_map_left, simulateQ_bind, StateT.run_bind,
          simulateQ_spec_query, memoImpl_world, bind_map_left, map_bind]
        exact bind_congr fun v => ih v record cache
      · by_cases hshort : IsShort bytes
        · have hint : internalImpl (.inl (.inr bytes)) = forward (.inl (.inr bytes)) := by
            simp only [internalImpl, hshort, ↓reduceIte]
          rw [memoImpl_world, bind_map_left, internal_run_query_bind,
            internal_forward_run _ hint, bind_map_left, bind_map_left, simulateQ_bind, StateT.run_bind,
            simulateQ_spec_query, memoImpl_world, bind_map_left, map_bind]
          exact bind_congr fun v => ih v record cache
        · have hint : internalImpl (.inl (.inr bytes)) = privateRead bytes := by
            simp only [internalImpl, hshort, ↓reduceIte]
          rw [memoImpl_world, bind_map_left, internal_run_query_bind, hint, simulateQ_bind,
            StateT.run_bind, memo_privateRead, bind_map_left, map_bind]
          exact bind_congr fun p => ih p.1 record p.2
      · rw [internal_forward_run _ rfl, bind_map_left]
        cases hm : record m with
        | some signature =>
            rw [memoImpl_sign_some m record signature hm, pure_bind, ih signature record cache,
              memo_run_query_bind, memoImpl_sign_some m record signature hm, pure_bind]
        | none =>
            rw [memoImpl_sign_none m record hm, bind_map_left, internal_run_query_bind,
              internal_forward_run _ rfl, bind_map_left, memo_run_query_bind,
              memoImpl_sign_none m record hm, bind_map_left, map_bind]
            exact bind_congr fun v => ih v _ cache

/-- Internalizing the memoizing adversary gives the memoizing adversary of the internalized one. -/
theorem internalize_memoAdv_main (adversary : Adversary) (pk : PublicKey) :
    (internalize (memoAdv adversary)).main pk = (memoAdv (internalize adversary)).main pk := by
  change (simulateQ internalImpl ((simulateQ memoImpl (adversary.main pk)).run' emptyRecord)).run' ∅ =
    (simulateQ memoImpl ((simulateQ internalImpl (adversary.main pk)).run' ∅)).run' emptyRecord
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, internal_memo_comm, Functor.map_map]

theorem internalize_memoAdv (adversary : Adversary) :
    internalize (memoAdv adversary) = memoAdv (internalize adversary) := by
  cases h : internalize (memoAdv adversary) with
  | mk main =>
      cases h' : memoAdv (internalize adversary) with
      | mk main' =>
          congr 1
          funext pk
          have := internalize_memoAdv_main adversary pk
          rw [h, h'] at this
          exact this

end FORS.Security.Memo

end
end

/-! ## Prepared sample -/
@[expose] public section

/-! One sample of the short-query experiment: independent seed material, canonical graph labels
and a uniform table on all remaining short inputs give a prepared cache and a fixed answer function.
That answer function agrees with the material and is consistent with the graph labels and their
surrogate boundary. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Assembly

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph

attribute [local instance] Classical.propDecidable

theorem OnlyW.counted {α : Type} (selected : OracleWorld.Domain → Prop) [DecidablePred selected]
    (oa : OracleComp OracleWorld α) (h : OnlyW oa) :
    OnlyW (Common.QueryCount.counted selected oa) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyW.pure' _
  | query_bind input next ih =>
      rw [OnlyW, isQueryBoundP_query_bind_iff] at h
      rw [Common.QueryCount.counted_query_bind, OnlyW, isQueryBoundP_query_bind_iff]
      refine ⟨h.1, fun answer => ?_⟩
      have hnext : OnlyW (next answer) := by
        have := h.2 answer
        split at this <;> simpa [OnlyW] using this
      have hbind : OnlyW (Common.QueryCount.counted selected (next answer) >>= fun result =>
          (pure (result.1, (if selected input then 1 else 0) + result.2) :
            OracleComp OracleWorld (α × Nat))) :=
        OnlyW.bind (ih answer hnext) (fun _ => OnlyW.pure' _)
      split <;> simpa [OnlyW] using hbind

/-- `pure` has the same distribution in any two lawful semantics. -/
theorem evalDistEq_pure {m₁ m₂ : Type → Type} [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂]
    [EvalDistSemantics m₁] [LawfulEvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₂] {α : Type} (value : α) :
    (pure value : m₁ α) =ᵈ (pure value : m₂ α) := EvalDistEq.of_forall_prEvent_eq fun p => by
  classical
  rw [prEvent_pure, prEvent_pure]

/-- A uniform query of `unifSpec` is the uniform `PMF`. -/
theorem evalDistEq_unifQuery_pmf (draw : ℕ) :
    (liftM (unifSpec.query draw) : ProbComp _) =ᵈ Cslib.Probability.PMF.uniformOfFintype (Fin (draw + 1)) := by
  refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun x => ?_
  rw [OracleComp.prEvent_liftM_query_eq_card_div, PMF.probOutput_eq_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    Finset.filter_eq' Finset.univ x]
  simp

/-- Two handlers with equal per-query distributions give equal simulated distributions. -/
theorem evalDist_simulateQ_congr {ι : Type} {spec : OracleSpec ι} {m₁ m₂ : Type → Type}
    [Monad m₁] [LawfulMonad m₁] [Monad m₂] [LawfulMonad m₂]
    [EvalDistSemantics m₁] [LawfulEvalDistSemantics m₁] [EvalDistSemantics m₂]
    [LawfulEvalDistSemantics m₂]
    (impl₁ : QueryImpl spec m₁) (impl₂ : QueryImpl spec m₂)
    (h : ∀ input, impl₁ input =ᵈ impl₂ input) {α : Type} (oa : OracleComp spec α) :
    simulateQ impl₁ oa =ᵈ simulateQ impl₂ oa := by
  induction oa using OracleComp.inductionOn with
  | pure value => simpa only [simulateQ_pure] using evalDistEq_pure value
  | query_bind input next ih =>
      rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
      exact (h input).bind ih

theorem evalDist_fixedRom_eq_fixedHashWorld (f : HashInput → HashOutput) {α : Type}
    (oa : OracleComp OracleWorld α) :
    simulateQ (fixedRom f) oa =ᵈ simulateQ (Prefix.fixedHashWorld f) oa := by
  refine evalDist_simulateQ_congr _ _ (fun input => ?_) oa
  cases input with
  | inl draw =>
      exact evalDistEq_unifQuery_pmf draw
  | inr bytes =>
      simp [fixedRom, Prefix.fixedHashWorld]
      exact evalDistEq_pure (m₁ := ProbComp) (m₂ := PMF) (f bytes)

/-- Canonical labels completed from independent answers and the boundary surrogates. -/
noncomputable def labelsOf (material : Material) (answers : CanonicalGraphLabels) : CanonicalGraphLabels :=
  completedLabels (graphOrder (PrunedGraph.active (parameter material)))
    (PrunedGraph.initialLabels (parameter material) (GraphCorrectness.materialSurrogates material)) answers

/-- The prepared cache: seed material, then every active canonical graph response. -/
noncomputable def preparedCache (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) : QueryCache HashSpec :=
  programGraphCache (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (graphOrder (PrunedGraph.active (parameter material)))
    (labelsOf material answers) (programCache ∅ seed material)

/-! ### Every sample is a consistent fixed answer function -/

theorem extend_cached {cache : QueryCache HashSpec} {table : Eager.Table} {input : HashInput}
    {answer : HashOutput} (h : cache input = some answer) : extend cache table input = answer := by
  simp [extend, h]

theorem preparedCache_other (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (input : HashInput) (hmiss : ∀ position, input ≠ canonicalGraphInput (parameter material)
      (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material) position
      (labelsOf material answers)) :
    preparedCache material seed answers input = programCache ∅ seed material input :=
  HiddenGraph.programGraphCache_preserves_other _ _ _ _ _ _ _ (fun position _ => hmiss position)

theorem preparedCache_parameter (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels) :
    preparedCache material seed answers (parameterInput seed) = some (parameterOutput material) := by
  rw [preparedCache_other material seed answers (parameterInput seed)
    (fun position => keySeedInput_ne_tweakableHashInput _ _ _ _ _), programCache_parameter]

theorem preparedCache_prf (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels) :
    preparedCache material seed answers (prfInput seed) = some (prf material) := by
  rw [preparedCache_other material seed answers (prfInput seed)
    (fun position => keySeedInput_ne_tweakableHashInput _ _ _ _ _), programCache_prf]

theorem preparedCache_secret (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (position : SecretPosition) :
    preparedCache material seed answers (secretInput seed material position) =
      some (material.2 position) := by
  rw [preparedCache_other material seed answers (secretInput seed material position)
    (fun other => keygenInput_ne_hashInput _ _ _ _ _ _), programCache_secret]

theorem preparedCache_label (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (position : Position) (hactive : PrunedGraph.active (parameter material) position) :
    preparedCache material seed answers (canonicalGraphInput (parameter material)
      (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material) position
      (labelsOf material answers)) = some (labelsOf material answers position) :=
  HiddenGraph.programGraphCache_label _ _ _ _ _ _ _ ((mem_graphOrder _ _).2 hactive)

/-- The answer function of one sample. -/
noncomputable def sampleFn (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) : QueryImpl HashSpec Id :=
  fun input => extend (preparedCache material seed answers) table input

theorem sample_agreement (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) : PreparedAgreement (sampleFn material seed answers table) seed material :=
  ⟨extend_cached (preparedCache_parameter material seed answers),
    extend_cached (preparedCache_prf material seed answers),
    fun position => extend_cached (preparedCache_secret material seed answers position)⟩

theorem sample_consistent (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) :
    GraphCorrectness.Consistent (sampleFn material seed answers table) (parameter material) seed
      (labelsOf material answers) := by
  intro position hactive
  rw [← GraphCorrectness.materialOts_eq _ seed material (sample_agreement material seed answers table),
    ← GraphCorrectness.materialFts_eq _ seed material (sample_agreement material seed answers table)]
  exact (extend_cached (preparedCache_label material seed answers position hactive)).symm

theorem sample_boundary (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) :
    GraphCorrectness.BoundaryCorrect (sampleFn material seed answers table) (parameter material) seed
      (labelsOf material answers) := by
  intro position value hboundary
  rw [← GraphCorrectness.materialSurrogates_eq _ seed material
    (sample_agreement material seed answers table)] at hboundary
  have hinactive := PrunedGraph.boundary_inactive _ _ position value hboundary
  have hnot : position ∉ graphOrder (PrunedGraph.active (parameter material)) :=
    fun hmem => hinactive ((mem_graphOrder _ _).1 hmem)
  simp only [labelsOf, completedLabels, hnot, ↓reduceIte]
  exact PrunedGraph.initialLabels_boundary _ _ position value hboundary

theorem sample_parameter (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) :
    evalWithAnswerFn (sampleFn material seed answers table)
      (derivePublicSeed seed : OracleComp HashSpec PublicParameter) = parameter material :=
  eval_parameter_prepared _ seed material (sample_agreement material seed answers table)

/-- Coordinates of one sample, read from its answer function. -/
noncomputable def sampleCoordinates (material : Material) (seed : MasterSeed)
    (answers : CanonicalGraphLabels) (table : Eager.Table) : HiddenGraph.Table :=
  HiddenGraph.coordinates
    (GraphCorrectness.otsSecrets (sampleFn material seed answers table) (parameter material) seed)
    (GraphCorrectness.ftsSecrets (sampleFn material seed answers table) (parameter material) seed)
    (labelsOf material answers)

theorem fixedHashWorld_countHashQueries (f : QueryImpl HashSpec Id) {α : Type}
    (oa : OracleComp OracleWorld α) :
    simulateQ (Prefix.fixedHashWorld f) (countHashQueries oa) =
      (simulateQ (Prefix.fixedWorldCost f) oa).run := by
  rw [countHashQueries, Common.QueryCount.simulate_withCost]
  congr 2
  funext input
  cases input <;> simp only [Prefix.fixedWorldCost, QueryImpl.withAddCost_apply] <;> rfl

end FORS.Security.Assembly
end

/-! ## Internalize game -/
@[expose] public section

/-! Internalizing long adversarial hash inputs for the deterministic-randomizer game, and the
fixed-function form of the game from its uniform `SK.seed`. `Seeded.sign` only makes short queries
(its randomizer derivation is 95 bytes), so the argument of `Reduction/Internalize` applies verbatim
with `signingOracle`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Det

variable [Params]

open Completeness SeedCoupling Short Internalize

attribute [local instance] Classical.propDecidable

theorem randomizerHashInput_short (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    IsShort (randomizerHashInput prf parameter message) := by
  simp only [IsShort, bound, randomizerHashInput_length]
  omega

theorem Only.deriveRandomizer (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    Only (FORS.deriveRandomizer prf parameter message :
      OracleComp HashSpec (Randomness × Randomness)) := by
  unfold FORS.deriveRandomizer
  exact Only.bind (Only.query (randomizerHashInput_short _ _ _)) (fun _ => Only.pure' _)

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit Seeded.finishSign
  FORS.Seeded.signAttempt

theorem Only.seededLoop (sk : FORS.Seeded.SecretKey) (message : Message) (step : Randomness) :
    ∀ attempts randomness, Only (FORS.Seeded.signDigestLoop sk message step attempts randomness :
      OracleComp HashSpec (Option (Randomness × Index)))
  | 0, _ => Only.pure' _
  | attempts + 1, randomness => by
      rw [FORS.Seeded.signDigestLoop]
      refine Only.bind (Short.Seeded.Only.signAttempt _ _ _) (fun result => ?_)
      cases result with
      | none => exact Only.seededLoop sk message step attempts (randomness + step)
      | some _ => exact Only.pure' _

/-- The deterministic signer is the derivation of the base and the step, the scan, and the common
assembly. -/
theorem seededSign_eq (sk : FORS.Seeded.SecretKey) (message : Message) :
    (FORS.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) = (do
      let walk ← FORS.deriveRandomizer sk.prf sk.parameter message
      let some (randomness, _) ← FORS.Seeded.signDigestLoop sk message walk.2 digestAttemptLimit walk.1
        | return none
      Seeded.finishSign sk message randomness) := by
  unfold FORS.Seeded.sign Seeded.finishSign
  rfl

theorem Only.seededSign (sk : FORS.Seeded.SecretKey) (message : Message) :
    Only (FORS.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) := by
  rw [seededSign_eq]
  refine Only.bind (Only.deriveRandomizer _ _ _) (fun walk => ?_)
  refine Only.bind (Only.seededLoop sk message _ _ _) (fun result => ?_)
  rcases result with _ | ⟨randomness, _⟩
  · exact Only.pure' _
  · exact Short.Only.finishSign _ _ _

theorem OnlyW.seededSign (sk : FORS.Seeded.SecretKey) (message : Message) :
    OnlyW (liftM (FORS.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) :
      OracleComp OracleWorld (Option Signature)) :=
  OnlyW.liftHash (Only.seededSign sk message)

/-! ### The Block relation for the deterministic signing oracle -/

noncomputable def gameImplDet (sk : FORS.Seeded.SecretKey) :
    QueryImpl AdvSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.ofLift OracleWorld (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
    signingOracle sk

noncomputable def leftProgD (sk : FORS.Seeded.SecretKey) {β : Type}
    (M : OracleComp AdvSpec β) : OracleComp OracleWorld (β × QueryLog SigningSpec) :=
  (simulateQ (gameImplDet sk) M).run

noncomputable def rightProgD (sk : FORS.Seeded.SecretKey) {β : Type}
    (M : OracleComp AdvSpec β) (long : QueryCache HashSpec) :
    OracleComp OracleWorld ((β × QueryCache HashSpec) × QueryLog SigningSpec) :=
  (simulateQ (gameImplDet sk) ((simulateQ internalImpl M).run long)).run

theorem leftProgD_bind (sk : FORS.Seeded.SecretKey) {β γ : Type} (M : OracleComp AdvSpec β)
    (k : β → OracleComp AdvSpec γ) :
    leftProgD sk (M >>= k) = leftProgD sk M >>= fun first =>
      (fun second => (second.1, first.2 ++ second.2)) <$> leftProgD sk (k first.1) := by
  simp only [leftProgD, simulateQ_bind, WriterT.run_bind]

theorem rightProgD_bind (sk : FORS.Seeded.SecretKey) {β γ : Type} (M : OracleComp AdvSpec β)
    (k : β → OracleComp AdvSpec γ) (long : QueryCache HashSpec) :
    rightProgD sk (M >>= k) long = rightProgD sk M long >>= fun first =>
      (fun second => (second.1, first.2 ++ second.2)) <$> rightProgD sk (k first.1.1) first.1.2 := by
  simp only [rightProgD, simulateQ_bind, StateT.run_bind, WriterT.run_bind]

def BlockD (sk : FORS.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β) : Prop :=
  ∀ short long, (leftView <$> leftRun (leftProgD sk M) (merge short long)) =ᵈ (rightView <$> rightRun (rightProgD sk M long) short)

theorem BlockD.bind {sk : FORS.Seeded.SecretKey} {β γ : Type} {M : OracleComp AdvSpec β}
    {k : β → OracleComp AdvSpec γ} (hM : BlockD sk M) (hk : ∀ value, BlockD sk (k value)) :
    BlockD sk (M >>= k) := by
  intro short long
  rw [leftProgD_bind, rightProgD_bind, leftRun_bind, rightRun_bind, map_bind, map_bind]
  let combine : (β × QueryLog SigningSpec) × Nat × QueryCache HashSpec →
      (γ × QueryLog SigningSpec) × Nat × QueryCache HashSpec →
      (γ × QueryLog SigningSpec) × Nat × QueryCache HashSpec :=
    fun first second => ((second.1.1, first.1.2 ++ second.1.2), first.2.1 + second.2.1, second.2.2)
  refine evalDist_bind_rel _ _ leftView rightView (hM short long) _ _
    (fun first => combine first <$> (leftView <$> leftRun (leftProgD sk (k first.1.1)) first.2.2))
    (fun first => ?_) (fun first => ?_)
  · simp only [leftRun_map, Functor.map_map]
    rfl
  · simp only [rightRun_map, Functor.map_map]
    exact evalDist_map_rel _ _ rightView leftView (hk first.1.1.1.1 first.2 first.1.1.1.2).symm
      (combine (rightView first)) _ _ (fun _ => rfl) (fun _ => rfl)

theorem BlockD.pure' (sk : FORS.Seeded.SecretKey) {β : Type} (value : β) :
    BlockD sk (pure value : OracleComp AdvSpec β) := by
  intro short long
  simp only [leftProgD, rightProgD, simulateQ_pure, StateT.run_pure, WriterT.run_pure, leftRun,
    rightRun, countShort, countHashQueries, Common.QueryCount.counted_pure,
    StateT.run_pure, map_pure]
  rfl

theorem rightProgD_forward (sk : FORS.Seeded.SecretKey) (input : AdvSpec.Domain)
    (hforward : internalImpl input = forward input) (long : QueryCache HashSpec) :
    rightProgD sk (liftM (AdvSpec.query input)) long =
      (fun result => ((result.1, long), result.2)) <$> leftProgD sk (liftM (AdvSpec.query input)) := by
  simp only [rightProgD, leftProgD, simulateQ_spec_query, hforward]
  change (simulateQ (gameImplDet sk) ((fun answer => (answer, long)) <$>
      (liftM (AdvSpec.query input) : OracleComp AdvSpec _))).run = _
  rw [simulateQ_map, simulateQ_spec_query, WriterT.run_map]

theorem BlockD.forward (sk : FORS.Seeded.SecretKey) (input : AdvSpec.Domain)
    (hforward : internalImpl input = forward input)
    (honly : OnlyW (gameImplDet sk input).run) :
    BlockD sk (liftM (AdvSpec.query input)) := by
  intro short long
  rw [rightProgD_forward sk input hforward long, rightRun_map, Functor.map_map]
  have hleft : leftProgD sk (liftM (AdvSpec.query input)) = (gameImplDet sk input).run := by
    simp only [leftProgD, simulateQ_spec_query]
  rw [hleft, leftRun_short _ honly short long, Functor.map_map]
  rfl

theorem BlockD.draw (sk : FORS.Seeded.SecretKey) (draw : unifSpec.Domain) :
    BlockD sk (liftM (AdvSpec.query (.inl (.inl draw)))) :=
  BlockD.forward sk _ rfl (by
    change OnlyW (liftM (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _) :
      WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
    exact OnlyW.writerLift (OnlyW.queryDraw draw))

theorem BlockD.short (sk : FORS.Seeded.SecretKey) {input : HashInput} (h : IsShort input) :
    BlockD sk (liftM (AdvSpec.query (.inl (.inr input)))) :=
  BlockD.forward sk _ (by simp only [internalImpl, h, ↓reduceIte]) (by
    change OnlyW (liftM (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) :
      WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
    exact OnlyW.writerLift (OnlyW.queryShort h))

theorem OnlyW.signingDet (sk : FORS.Seeded.SecretKey) (message : Message) :
    OnlyW (signingOracle sk message).run := by
  simp only [signingOracle, QueryImpl.run_withLogging_apply]
  exact OnlyW.bind (OnlyW.seededSign sk message) (fun _ => OnlyW.pure' _)

theorem BlockD.signing (sk : FORS.Seeded.SecretKey) (message : Message) :
    BlockD sk (liftM (AdvSpec.query (.inr message))) :=
  BlockD.forward sk _ rfl (by
    change OnlyW (signingOracle sk message).run
    exact OnlyW.signingDet sk message)

theorem gameImplDet_liftWorld (sk : FORS.Seeded.SecretKey) {α : Type}
    (x : OracleComp OracleWorld α) :
    (simulateQ (gameImplDet sk) (liftWorld x)).run = (fun value => (value, ∅)) <$> x := by
  rw [liftWorld, ← QueryImpl.simulateQ_compose]
  have himpl : (gameImplDet sk ∘ₛ liftWorldImpl) =
      QueryImpl.ofLift OracleWorld (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) := by
    funext t
    change simulateQ (gameImplDet sk) (liftM (AdvSpec.query (Sum.inl t))) = _
    rw [simulateQ_spec_query]
    rfl
  rw [himpl, run_simulateQ_ofLift_writer]

theorem BlockD.long (sk : FORS.Seeded.SecretKey) {input : HashInput} (h : ¬IsShort input) :
    BlockD sk (liftM (AdvSpec.query (.inl (.inr input)))) := by
  intro short long
  have hleft : leftProgD sk (liftM (AdvSpec.query (.inl (.inr input)))) =
      (fun answer => (answer, ∅)) <$>
        (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) := by
    simp only [leftProgD, simulateQ_spec_query]
    change (liftM (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) :
      WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run = _
    rw [WriterT.run_liftM]
  have hlookup : merge short long input = long input := by simp [merge, h]
  rw [hleft, leftRun_map]
  have hint : simulateQ internalImpl (liftM (AdvSpec.query (.inl (.inr input))) : OracleComp AdvSpec _) =
      privateRead input := by
    rw [simulateQ_spec_query]
    simp only [internalImpl, h, ↓reduceIte]
  unfold rightProgD
  rw [hint]
  cases hc : long input with
  | some answer =>
      have hread : (privateRead input).run long = pure (answer, long) := by
        simp only [StateT.run, privateRead, hc]
      rw [hread]
      simp only [leftRun, countShort, rightRun, countHashQueries, simulateQ_pure, WriterT.run_pure,
        Common.QueryCount.counted_pure, StateT.run_pure, map_pure]
      rw [Common.QueryCount.counted_query, simulateQ_map, simulateQ_spec_query, StateT.run_map]
      change _ <$> (_ <$> (_ <$> (randomOracle (spec := HashSpec) input).run (merge short long))) =ᵈ _
      rw [QueryImpl.withCaching_run_some _ (hlookup.trans hc)]
      simp [leftView, rightView, ShortQuery, h]
  | none =>
      have hread : (privateRead input).run long =
          (fun answer => (answer, long.cacheQuery input answer)) <$>
            liftWorld (liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp OracleWorld HashOutput) := by
        simp only [StateT.run, privateRead, hc]
      rw [hread, simulateQ_map, WriterT.run_map, gameImplDet_liftWorld, Functor.map_map, rightRun_map,
        rightRun_map, rightRun_liftProb, Functor.map_map, Functor.map_map, leftRun_longQuery h,
        QueryImpl.withCaching_run_none _ (hlookup.trans hc)]
      simp only [Functor.map_map]
      have hsample : (uniformSampleImpl (spec := HashSpec) input : ProbComp HashOutput) =ᵈ ($ᵗ HashOutput : ProbComp HashOutput) := by
        exact EvalDistEq.rfl
      refine evalDist_map_congr_of_evalDist_eq _ _ hsample _ _ (fun answer => ?_)
      simp only [leftView, rightView, merge_cacheQuery_long short long h]

theorem BlockD.query (sk : FORS.Seeded.SecretKey) (input : AdvSpec.Domain) :
    BlockD sk (liftM (AdvSpec.query input)) := by
  rcases input with (draw | bytes) | message
  · exact BlockD.draw sk draw
  · by_cases h : IsShort bytes
    · exact BlockD.short sk h
    · exact BlockD.long sk h
  · exact BlockD.signing sk message

theorem blockD_all (sk : FORS.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β) :
    BlockD sk M := by
  induction M using OracleComp.inductionOn with
  | pure value => exact BlockD.pure' sk value
  | query_bind input next ih => exact (BlockD.query sk input).bind ih

/-! ### The whole deterministic game -/

theorem leftProgD_internal (sk : FORS.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β) :
    leftProgD sk ((simulateQ internalImpl M).run' ∅) =
      (fun result => (result.1.1, result.2)) <$> rightProgD sk M ∅ := by
  simp only [leftProgD, rightProgD, StateT.run'_eq, simulateQ_map, WriterT.run_map]

/-- The deterministic game after `SK.seed`: key generation from it, the run and the verification. -/
noncomputable def gameAfterSeedDet (adversary : Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld Bool := do
  let (pk, sk) ← liftM (FORS.Seeded.keygenFromSeed seed)
  let ((forgery, log) : Forgery × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

theorem gameCore_eq_sampling (adversary : Adversary) :
    gameCore adversary =
      (liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>= gameAfterSeedDet adversary :=
  rfl

theorem gameAfterSeedDet_eq (adversary : Adversary) (seed : MasterSeed) :
    gameAfterSeedDet adversary seed = (liftM (FORS.Seeded.keygenFromSeed seed) :
      OracleComp OracleWorld _) >>= fun keys =>
        leftProgD keys.2 (adversary.main keys.1) >>= verifyPart keys.1 := rfl

theorem restD_rel (adversary : Adversary) (keys : PublicKey × FORS.Seeded.SecretKey)
    (short : QueryCache HashSpec) :
    ((fun result => result.1) <$>
        leftRun (leftProgD keys.2 (adversary.main keys.1) >>= verifyPart keys.1) (merge short ∅)) =ᵈ ((fun result => result.1) <$>
        rightRun (leftProgD keys.2 ((internalize adversary).main keys.1) >>= verifyPart keys.1) short) := by
  rw [show (internalize adversary).main keys.1 =
      (simulateQ internalImpl (adversary.main keys.1)).run' ∅ from rfl, leftProgD_internal,
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  simp only [rightRun_map, bind_map_left]
  refine evalDist_bind_rel _ _ leftView rightView (blockD_all keys.2 _ short ∅) _ _
    (fun first => (fun second => (second.1.1, first.2.1 + second.1.2)) <$>
      leftRun (verifyPart keys.1 first.1) first.2.2) (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    change _ =ᵈ _ <$> leftRun (verifyPart keys.1 (first.1.1.1.1, first.1.1.2))
      (merge first.2 first.1.1.1.2)
    rw [leftRun_short _ (OnlyW.verifyPart _ _), Functor.map_map]
    rfl

theorem gameAfterSeedDet_rel (adversary : Adversary) (seed : MasterSeed) (short : QueryCache HashSpec) :
    ((fun result => result.1) <$> leftRun (gameAfterSeedDet adversary seed) (merge short ∅)) =ᵈ ((fun result => result.1) <$> rightRun (gameAfterSeedDet (internalize adversary) seed) short) := by
  rw [gameAfterSeedDet_eq, gameAfterSeedDet_eq, leftRun_bind, rightRun_bind, map_bind, map_bind]
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)), Functor.map_map]
        rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= verifyPart first.1.1.1) first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (restD_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (leftProgD first.1.1.2 ((internalize adversary).main first.1.1.1) >>=
        verifyPart first.1.1.1) first.2)
      (leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= verifyPart first.1.1.1)
        (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

theorem experiment_eq_rightRun (adversary : Adversary) :
    experiment adversary = (fun result => result.1) <$> rightRun (gameCore adversary) ∅ := by
  rw [experiment, rightRun, ← simulateQ_countHashQueries]
  rfl

attribute [local irreducible] sampleMasterSeed in
theorem evalDist_experiment_internalize (adversary : Adversary) :
    experiment (internalize adversary) =ᵈ
      (fun result => result.1) <$> leftRun (gameCore adversary) ∅ := by
  rw [experiment_eq_rightRun, gameCore_eq_sampling, gameCore_eq_sampling,
    show leftRun ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
        gameAfterSeedDet adversary) ∅ =
      leftRun ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
        gameAfterSeedDet adversary) (merge ∅ ∅) by rw [merge_empty],
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  symm
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftProb _), Functor.map_map]; rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (gameAfterSeedDet adversary first.1.1) first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (gameAfterSeedDet_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (gameAfterSeedDet (internalize adversary) first.1.1) first.2)
      (leftRun (gameAfterSeedDet adversary first.1.1) (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

/-! ### The internalized deterministic game only queries short inputs; its fixed-function form -/

theorem OnlyW.gameImplDet (sk : FORS.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β)
    (h : OnlyAdv M) : OnlyW (simulateQ (gameImplDet sk) M).run := by
  induction M using OracleComp.inductionOn with
  | pure value => simp [OnlyW]
  | query_bind input next ih =>
      rw [OnlyAdv, isQueryBoundP_query_bind_iff] at h
      have hnext : ∀ answer, OnlyAdv (next answer) := fun answer => by
        have := h.2 answer
        split at this <;> simpa [OnlyAdv] using this
      rw [simulateQ_bind, WriterT.run_bind]
      refine OnlyW.bind ?_ (fun result => OnlyW.map _ (ih result.1 (hnext result.1)))
      rw [simulateQ_spec_query]
      rcases input with (draw | bytes) | message
      · change OnlyW (liftM (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _) :
          WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
        exact OnlyW.writerLift (OnlyW.queryDraw draw)
      · have hshort : IsShort bytes := by
          rcases h.1 with hnot | hzero
          · simpa [LongAdv] using hnot
          · omega
        change OnlyW (liftM (liftM (OracleWorld.query (.inr bytes)) : OracleComp OracleWorld _) :
          WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
        exact OnlyW.writerLift (OnlyW.queryShort hshort)
      · change OnlyW (signingOracle sk message).run
        exact OnlyW.signingDet sk message

end FORS.Security.Det
end

/-! ## Cost program -/
@[expose] public section

/-! The graph-view cost program of the deterministic-randomizer game. The randomizer base
`R0` of a message is read from a table `rnd` of full hash outputs indexed by message; its one
derivation hash call is charged as a one-unit tick, so the cost program preserves the joint law of output and original
hash cost whenever `rnd` holds the answers at `SK.prf`'s randomizer-derivation inputs. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Det

variable [Params]

open Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView

/-- Randomizer-base derivation outputs (`R0`), by message. -/
abbrev RTable := Message → HashOutput

/-- One half of every randomizer derivation output, by message: the base randomizers, or the step
halves. -/
abbrev LTable := Message → Randomness

/-- The hash output whose first 18 bytes are `low`, followed by the low `256 - 144 = 112` bits of
`high` (the bits of `high` past the output are dropped). -/
def joinHalves (low high : Digest) : HashOutput :=
  BitVec.ofNat hashOutputBits (high.toNat * 2 ^ digestBits + low.toNat)

/-- The part of a step half that a hash output holds after its first 18 bytes: its low 112 bits,
zero-extended. -/
def clipHigh (high : Randomness) : Randomness := upperHash (joinHalves 0 high)

theorem joinHalves_toNat (low high : Digest) :
    (joinHalves low high).toNat = (high.toNat * 2 ^ 144 + low.toNat) % 2 ^ 256 := by
  rw [joinHalves, BitVec.toNat_ofNat]
  rfl

theorem truncateHash_toNat (output : HashOutput) : (truncateHash output).toNat = output.toNat % 2 ^ 144 := by
  rw [truncateHash, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
  rfl

theorem upperHash_toNat (output : HashOutput) :
    (upperHash output).toNat = output.toNat / 2 ^ 144 % 2 ^ 144 := by
  rw [upperHash, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rfl

/-- The kept part of a step half is its low 112 bits. -/
theorem clipHigh_toNat (high : Randomness) : (clipHigh high).toNat = high.toNat % 2 ^ 112 := by
  rw [clipHigh, upperHash_toNat, joinHalves_toNat, show (0 : Digest).toNat = 0 from rfl]
  omega

theorem truncateHash_joinHalves (low high : Digest) : truncateHash (joinHalves low high) = low := by
  apply BitVec.eq_of_toNat_eq
  rw [truncateHash_toNat, joinHalves_toNat]
  have hl : low.toNat < 2 ^ 144 := low.isLt
  omega

theorem upperHash_joinHalves (low high : Digest) : upperHash (joinHalves low high) = clipHigh high := by
  apply BitVec.eq_of_toNat_eq
  rw [clipHigh_toNat, upperHash_toNat, joinHalves_toNat]
  have hl : low.toNat < 2 ^ 144 := low.isLt
  omega

theorem joinHalves_truncate (x : HashOutput) : joinHalves (truncateHash x) (upperHash x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [joinHalves_toNat, truncateHash_toNat, upperHash_toNat]
  have hx : x.toNat < 2 ^ 256 := x.isLt
  omega

/-- Only the kept part of the step half matters. -/
theorem joinHalves_clipHigh (low high : Digest) : joinHalves low (clipHigh high) = joinHalves low high := by
  apply BitVec.eq_of_toNat_eq
  rw [joinHalves_toNat, joinHalves_toNat, clipHigh_toNat]
  omega

/-- Adding a step half changes the kept part of another one exactly when its own kept part is not
zero. -/
theorem clipHigh_add_eq_iff (high other : Randomness) :
    clipHigh (high + other) = clipHigh other ↔ clipHigh high = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, clipHigh_toNat, clipHigh_toNat, clipHigh_toNat,
    BitVec.toNat_add, show (0 : Randomness).toNat = 0 from rfl]
  show (high.toNat + other.toNat) % 2 ^ 144 % 2 ^ 112 = other.toNat % 2 ^ 112 ↔ high.toNat % 2 ^ 112 = 0
  omega

theorem clipHigh_upperHash (x : HashOutput) : clipHigh (upperHash x) = upperHash x := by
  have h := upperHash_joinHalves (truncateHash x) (upperHash x)
  rw [joinHalves_truncate] at h
  exact h.symm

theorem clipHigh_clipHigh (high : Randomness) : clipHigh (clipHigh high) = clipHigh high :=
  clipHigh_upperHash _

/-- The randomizer table with base randomizers `lows` and step halves `highs`. -/
def joinTable (lows highs : LTable) : RTable := fun message => joinHalves (lows message) (highs message)

theorem joinTable_update (lows highs : LTable) (message : Message) (low : Randomness) :
    joinTable (Function.update lows message low) highs =
      Function.update (joinTable lows highs) message (joinHalves low (highs message)) := by
  funext m
  by_cases h : m = message
  · subst h
    simp [joinTable]
  · simp [joinTable, Function.update_of_ne h]

/-- The deterministic signer from a scan of `attempts` trials starting at `start`. -/
def seededFrom (sk : Seeded.SecretKey) (message : Message) (step : Randomness) (attempts : Nat)
    (start : Randomness) : OracleComp HashSpec (Option Signature) := do
  let some (randomness, _) ← Seeded.signDigestLoop sk message step attempts start | return none
  Seeded.finishSign sk message randomness

theorem eval_deriveRandomizer (f : QueryImpl HashSpec Id) (prf : HashOutput)
    (parameter : PublicParameter) (message : Message) :
    evalWithAnswerFn f (deriveRandomizer prf parameter message : OracleComp HashSpec (Randomness × Randomness)) =
      (truncateHash (f (randomizerHashInput prf parameter message)),
        walkStep (upperHash (f (randomizerHashInput prf parameter message)))) := by
  simp only [deriveRandomizer, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

theorem eval_signAttempt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (message : Message)
    (randomness : Randomness) :
    evalWithAnswerFn f (Seeded.signAttempt sk message randomness : OracleComp HashSpec (Option Index)) =
      if Landed sk.parameter (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness firstCall : OracleComp HashSpec HashOutput)))
      then some (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness firstCall : OracleComp HashSpec HashOutput)))
      else none := by
  simp only [Seeded.signAttempt, evalWithAnswerFn_bind]
  split <;> rfl

end FORS.Security.Det
end

/-! ## Until seed -/
@[expose] public section

/-! Probabilistic semantics of the graph-view game with an explicit cost trace, and the exact
"identical until the seed is named" comparison for two fixed answer functions. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Stop

variable [Params]

open Completeness HiddenCost GraphView

attribute [local instance] Classical.propDecidable

/-- Private draws are real; ordinary queries read a fixed function; reveals read a fixed table;
honest-work ticks are free here (their cost is kept in the trace); an honest read reads the fixed
function at the raw input it stands for. -/
noncomputable def fixedCostP (f : HashInput → HashOutput) (table : HiddenGraph.Table) :
    QueryImpl CostSpec ProbComp
  | .inl (.inl draw) => liftM (unifSpec.query draw)
  | .inl (.inr (.inl input)) => pure (f input)
  | .inl (.inr (.inr coordinate)) => pure (table coordinate)
  | .inr (.inl _) => pure ()
  | .inr (.inr honest) => pure (f (HonestInputs.toInput honest))

/-- The run of a cost computation under a fixed function and table. Irreducible: it is read
through its equations, and an elaborator that puts a hypothesis on its support in weak head
normal form would otherwise run the computation. -/
@[irreducible] noncomputable def costRun {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (computation : OracleComp CostSpec α) : ProbComp (α × List (Entry HashInput)) :=
  simulateQ (fixedCostP f table) (trace computation)

theorem costRun_pure {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table) (value : α) :
    costRun f table (pure value) = pure (value, []) := by
  simp [costRun, trace_pure]

theorem costRun_query_bind {α : Type} (f : HashInput → HashOutput) (table : HiddenGraph.Table)
    (input : CostSpec.Domain) (next : CostSpec.Range input → OracleComp CostSpec α) :
    costRun f table (liftM (CostSpec.query input) >>= next) =
      fixedCostP f table input >>= fun answer =>
        (fun result => (result.1, recorded input ++ result.2)) <$> costRun f table (next answer) := by
  rw [costRun, trace_query_bind, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_map, costRun]

theorem liftM_id_pmf {α : Type} (x : α) : (liftM (show Id α from x) : PMF α) = PMF.pure x := rfl

theorem evalDist_liftM_id {α : Type} (x : α) :
    (liftM (show Id α from x) : PMF α) =ᵈ (pure x : ProbComp α) := by
  rw [liftM_id_pmf]
  exact Assembly.evalDistEq_pure x

/-! ### Identical until a marked ordinary input -/

/-- Some ordinary input of the trace satisfies the marker. -/
def Hits (marked : HashInput → Prop) (entries : List (Entry HashInput)) : Prop :=
  ∃ input, Sum.inl input ∈ entries ∧ marked input

/-! ### Capping the original budget -/

theorem cap_query_bind' {α : Type} (input : CostSpec.Domain)
    (next : CostSpec.Range input → OracleComp CostSpec α) (budget : Nat) :
    cap (liftM (CostSpec.query input) >>= next) budget =
      if sourceCost input ≤ budget then
        liftM (CostSpec.query input) >>= fun value => cap (next value) (budget - sourceCost input)
      else pure none := rfl

end FORS.Security.Stop
end

/-! ## Seed free game -/
@[expose] public section

/-! The seed-free, budget-capped graph-view game: the canonical graph cache and answer function of
a sample without any seed-addressed entry, the seed-free run and experiment averaged over
independent material, graph labels and remaining answers, and its win event. `Reduction/SeedElimination` bounds
the SUF-CMA advantage of the deterministic signer by this game plus the cost of naming the seed. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Reduce

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph Assembly Stop HiddenCost
  GraphView

attribute [local instance] Classical.propDecidable

theorem programGraphCache_congr_base (parameter : PublicParameter)
    (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret : ForsSecrets) (positions : List Position)
    (labels : CanonicalGraphLabels) (base base' : QueryCache HashSpec) (input : HashInput)
    (h : base input = base' input) :
    programGraphCache parameter otsSecret ftsSecret positions labels base input =
      programGraphCache parameter otsSecret ftsSecret positions labels base' input := by
  induction positions generalizing base base' with
  | nil => exact h
  | cons first rest ih =>
      apply ih
      by_cases heq : input = canonicalGraphInput parameter otsSecret ftsSecret first labels
      · subst heq
        show (base.cacheQuery _ _) _ = (base'.cacheQuery _ _) _
        simp [QueryCache.cacheQuery_self]
      · show (base.cacheQuery _ _) input = (base'.cacheQuery _ _) input
        rw [QueryCache.cacheQuery_of_ne _ _ heq, QueryCache.cacheQuery_of_ne _ _ heq]
        exact h

/-- The canonical graph cache without any seed-addressed entry. -/
noncomputable def graphCache (material : Material) (answers : CanonicalGraphLabels) :
    QueryCache HashSpec :=
  programGraphCache (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (graphOrder (PrunedGraph.active (parameter material)))
    (labelsOf material answers) ∅

noncomputable def graphFn (material : Material) (answers : CanonicalGraphLabels) (table : Eager.Table) :
    HashInput → HashOutput :=
  extend (graphCache material answers) table

noncomputable def graphCoordinates (material : Material) (answers : CanonicalGraphLabels) :
    HiddenGraph.Table :=
  HiddenGraph.coordinates (GraphCorrectness.materialOts material) (GraphCorrectness.materialFts material)
    (labelsOf material answers)

theorem sampleFn_agree (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) (input : HashInput) (hnot : ¬SeedGuess.SeedHit input seed) :
    sampleFn material seed answers table input = graphFn material answers table input := by
  simp only [sampleFn, graphFn, extend, preparedCache, graphCache]
  rw [programGraphCache_congr_base _ _ _ _ _ _ ∅ input (programCache_agreeOutside ∅ seed material input hnot)]

theorem sampleCoordinates_eq (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) :
    sampleCoordinates material seed answers table = graphCoordinates material answers := by
  rw [sampleCoordinates, graphCoordinates,
    ← GraphCorrectness.materialOts_eq _ seed material (sample_agreement material seed answers table),
    ← GraphCorrectness.materialFts_eq _ seed material (sample_agreement material seed answers table)]

def Win (result : Option Bool × List (Entry HashInput)) : Prop :=
  ∃ value, result.1 = some value ∧ value = true

theorem probEvent_bind_le_add {α β γ δ : Type} (p : ProbComp α) (k : α → ProbComp β)
    (k₁ : α → ProbComp γ) (k₂ : α → ProbComp δ) (event : β → Prop) (event₁ : γ → Prop)
    (event₂ : δ → Prop) (h : ∀ a, Pr{let x ← k a}[event x] ≤ Pr{let x ← k₁ a}[event₁ x] + Pr{let x ← k₂ a}[event₂ x]) :
    Pr{let x ← p >>= k}[event x] ≤ Pr{let x ← p >>= k₁}[event₁ x] + Pr{let x ← p >>= k₂}[event₂ x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  rw [← tsum_add]
  exact tsum_le_tsum fun a => (mul_le_mul' le_rfl (h a)).trans_eq (mul_add ..)

theorem probEvent_bind_le_of {α β : Type} (p : ProbComp α) (k : α → ProbComp β) (event : β → Prop)
    (bound : ℝ≥0∞) (h : ∀ a, Pr{let x ← k a}[event x] ≤ bound) : Pr{let x ← p >>= k}[event x] ≤ bound := by
  rw [OracleComp.prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' a, Pr{let x ← p}[x = a] * bound := tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ ≤ bound := by
      rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

theorem probEvent_bind_mono {α β : Type} (p : ProbComp α) (k₁ k₂ : α → ProbComp β)
    (event : β → Prop) (h : ∀ a, Pr{let x ← k₁ a}[event x] ≤ Pr{let x ← k₂ a}[event x]) :
    Pr{let x ← p >>= k₁}[event x] ≤ Pr{let x ← p >>= k₂}[event x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  exact tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)

end FORS.Security.Reduce
end

/-! ## Win value -/
@[expose] public section

/-! The budgeted win value of a graph-view cost program on a fixed answer function, and the
comparisons it supports: monotonicity in the budget, averaging a family of continuations, and
lifted private randomness. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.DetValue

variable [Params]

open HiddenCost GraphView Stop

attribute [local instance] Classical.propDecidable

variable (g : HashInput → HashOutput) (c : HiddenGraph.Table)

/-! ### Averaging uniform tables -/

omit g c in
/-- Splitting one coordinate off a uniform table. -/
theorem tsum_uniform_update {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    [SampleableType R] [SampleableType (D → R)] (i : D) (G : (D → R) → ℝ≥0∞) :
    ∑' table, Pr{let x ← ($ᵗ (D → R) : ProbComp (D → R))}[x = table] * G table =
      ∑' a, Pr{let x ← ($ᵗ R : ProbComp R)}[x = a] * ∑' table, Pr{let x ← ($ᵗ (D → R) : ProbComp (D → R))}[x = table] *
        G (Function.update table i a) := by
  have h := uniformSample_bind_update_evalDistEq (D := D) (R := R) i
  calc
    _ = ∑' table, Pr{let x ← (do
          let u ← ($ᵗ R : ProbComp R)
          let table ← ($ᵗ (D → R) : ProbComp (D → R))
          pure (Function.update table i u))}[x = table] * G table := by
      refine tsum_congr fun table => ?_
      rw [(h.symm).prEvent_eq _]
    _ = _ := by
      rw [OracleComp.tsum_prEvent_bind_mul]
      refine tsum_congr fun a => ?_
      rw [OracleComp.tsum_prEvent_bind_mul]
      simp only [OracleComp.tsum_prEvent_pure_mul]

omit g c in
theorem tsum_prob_mul_le {ρ : Type} (p : ProbComp ρ) (C : ℝ≥0∞) :
    ∑' x, Pr{let y ← p}[y = x] * C ≤ C := by
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left bot_le (OracleComp.tsum_prEvent_le_one _)

/-! ### One message: a derived randomizer base read once is a fresh uniform start -/

/-! ### The adversary's interaction as a cost program -/

open Internalize ForsPotential

attribute [local irreducible] digestAttemptLimit

noncomputable instance rtableSampleable : SampleableType Det.RTable := SampleableType.ofFintype Det.RTable

noncomputable instance ltableSampleable : SampleableType Det.LTable := SampleableType.ofFintype Det.LTable

/-! ### The deterministic signer is deterministic on a fixed answer function -/

attribute [local irreducible] ReferenceChoice.search encodingAttemptLimit

/-! ### Memoizing at the cost level -/

open Memo in
/-! ### Game level -/

end FORS.Security.DetValue
end

/-! ## Seed elimination -/
@[expose] public section

/-! **Seed elimination for the deterministic-randomizer game.** The SUF-CMA advantage against
`Seeded.sign` is at most the seed-free, budget-capped win probability of the internalized
memoizing adversary, plus `2 q / 2^256` for naming a hidden key value: `SK.seed` in a derivation
input or a key-seed input, or `SK.prf` in a randomizer-derivation input. The statement keeps
`3 q / 2^256`, its consumers' slack.

The eager table is split at `SK.prf`'s randomizer-derivation inputs into an independent uniform
randomizer table; the two runs agree until such an input is queried. Memoizing and then averaging
the randomizer table (one base `R0` per message, each read at most once) gives the fresh-randomizer cost game. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.Det

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel Graph Assembly Stop HiddenCost
  GraphView Reduce DetValue

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-! ### Randomizer-derivation inputs -/

/-- This input derives a randomizer from the given `SK.prf`. -/
def RandHit (input : HashInput) (prf : HashOutput) : Prop :=
  ∃ parameter message, randomizerHashInput prf parameter message = input

theorem randHit_unique {input : HashInput} {prf prf' : HashOutput}
    (h : RandHit input prf) (h' : RandHit input prf') : prf = prf' := by
  obtain ⟨parameter, message, heq⟩ := h
  obtain ⟨parameter', message', heq'⟩ := h'
  exact (randomizerHashInput_injective (heq.trans heq'.symm)).1

theorem randHit_probability_le (input : HashInput) :
    Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[(RandHit input) x] ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
  rw [SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter (RandHit input)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro prf hprf prf' hprf'
    exact randHit_unique (Finset.mem_filter.mp hprf).2 (Finset.mem_filter.mp hprf').2
  rw [show Fintype.card HashOutput = 2 ^ 256 by simp [hashOutputBits], Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

/-- The inputs whose answers the seed-free run must not see. -/
def Marked (seed : MasterSeed) (prf : HashOutput) (input : HashInput) : Prop :=
  SeedGuess.SeedHit input seed ∨ RandHit input prf

/-- Ordinary entries of a trace. -/
def ordinaryCount : List (Entry HashInput) → Nat
  | [] => 0
  | .inl _ :: rest => ordinaryCount rest + 1
  | .inr _ :: rest => ordinaryCount rest

theorem ordinaryCount_le_traceCost (entries : List (Entry HashInput)) :
    ordinaryCount entries ≤ traceCost entries := by
  induction entries with
  | nil => simp [ordinaryCount, traceCost]
  | cons entry rest ih =>
      cases entry with
      | inl input => simp only [ordinaryCount, traceCost, List.map_cons, List.sum_cons, entryCost] at ih ⊢; omega
      | inr amount => simp only [ordinaryCount, traceCost, List.map_cons, List.sum_cons, entryCost] at ih ⊢; omega

theorem trace_marked_probability {S : Type} (secret : ProbComp S) (Bad : S → HashInput → Prop)
    (ε : ℝ≥0∞) (hε : ∀ input, Pr{let s ← secret}[Bad s input] ≤ ε)
    (entries : List (Entry HashInput)) :
    Pr{let s ← secret}[Hits (Bad s) entries] ≤ ordinaryCount entries * ε := by
  induction entries with
  | nil => simp [Hits, ordinaryCount]
  | cons entry rest ih =>
      cases entry with
      | inl input =>
          have hevent : (fun s => Hits (Bad s) (.inl input :: rest)) =
              fun s => Bad s input ∨ Hits (Bad s) rest := by
            funext s
            apply propext
            constructor
            · rintro ⟨x, hx, hm⟩
              rcases List.mem_cons.1 hx with heq | hx
              · cases heq
                exact Or.inl hm
              · exact Or.inr ⟨x, hx, hm⟩
            · rintro (hm | ⟨x, hx, hm⟩)
              · exact ⟨input, List.mem_cons_self, hm⟩
              · exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩
          rw [hevent]
          refine (prEvent_or_le _ _ _).trans ?_
          refine (add_le_add (hε input) ih).trans (le_of_eq ?_)
          simp only [ordinaryCount, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          rw [add_comm]
      | inr amount =>
          have hevent : (fun s => Hits (Bad s) (.inr amount :: rest)) =
              fun s => Hits (Bad s) rest := by
            funext s
            apply propext
            constructor
            · rintro ⟨x, hx, hm⟩
              rcases List.mem_cons.1 hx with heq | hx
              · cases heq
              · exact ⟨x, hx, hm⟩
            · rintro ⟨x, hx, hm⟩
              exact ⟨x, List.mem_cons_of_mem _ hx, hm⟩
          rw [hevent]
          simpa only [ordinaryCount] using ih

/-- Naming a hidden secret, drawn independently of a run whose traces cost at most `q`, where each
input names it with probability at most `ε`. -/
theorem marked_hit_le {S Ω γ : Type} (secret : ProbComp S) (Bad : S → HashInput → Prop) (ε : ℝ≥0∞)
    (hε : ∀ input, Pr{let s ← secret}[Bad s input] ≤ ε) (program : ProbComp Ω)
    (entries : Ω → List (Entry HashInput)) (q : ℕ)
    (hcost : ∀ result ∈ support program, traceCost (entries result) ≤ q) (pack : S → Ω → γ)
    (event : γ → Prop) (hevent : ∀ s result, event (pack s result) → Hits (Bad s) (entries result)) :
    Pr{let x ← secret >>= fun s => pack s <$> program}[event x] ≤ q * ε := by
  calc
    _ = Pr{let x ← program >>= fun result => (fun s => pack s result) <$> secret}[event x] := by
      have h := OracleComp.EvalDistEq.bind_bind_swap secret program
        (fun s result => (pure (pack s result) : ProbComp _))
      simp only [bind_pure_comp] at h
      exact h.prEvent_eq _
    _ ≤ ∑' result, Pr{let x ← program}[x = result] * (q * ε) := by
      rw [OracleComp.prEvent_bind_eq_tsum]
      refine tsum_le_tsum fun result => ?_
      by_cases hr : result ∈ support program
      · refine mul_le_mul' le_rfl ?_
        rw [prEvent_map]
        refine (prEvent_mono_of_support _ _ _ fun s _ hs => hevent s result hs).trans ?_
        refine (trace_marked_probability secret Bad ε hε (entries result)).trans ?_
        refine mul_le_mul' ?_ le_rfl
        exact_mod_cast (ordinaryCount_le_traceCost _).trans (hcost result hr)
      · rw [(prEvent_eq_zero_of_not_mem_support _) hr]
        simp
    _ ≤ q * ε := tsum_prob_mul_le _ _

/-! ### Splitting the eager table at `SK.prf`'s randomizer-derivation inputs -/

/-- The short input deriving the randomizer base of `message`. -/
def randIn (prf : HashOutput) (parameter : PublicParameter) (message : Message) : ShortIn :=
  ⟨randomizerHashInput prf parameter message, randomizerHashInput_short prf parameter message⟩

theorem randIn_injective {prf : HashOutput} {parameter : PublicParameter} {message message' : Message}
    (h : randIn prf parameter message = randIn prf parameter message') :
    message = message' :=
  (randomizerHashInput_injective (congrArg Subtype.val h)).2.2

/-- The table with its randomizer-derivation entries for `(prf, parameter)` taken from `rnd`. -/
noncomputable def plant (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) : Eager.Table := fun input =>
  if h : ∃ message : Message, input = randIn prf parameter message then
    rnd (Classical.choose h)
  else table input

theorem plant_randIn (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) (message : Message) :
    plant prf parameter table rnd (randIn prf parameter message) = rnd message := by
  have h : ∃ message' : Message,
      randIn prf parameter message = randIn prf parameter message' := ⟨message, rfl⟩
  rw [plant, dite_eq_left h]
  rw [randIn_injective (Classical.choose_spec h).symm]

theorem plant_other (prf : HashOutput) (parameter : PublicParameter) (table : Eager.Table)
    (rnd : RTable) (input : ShortIn) (hinput : ∀ message, input ≠ randIn prf parameter message) :
    plant prf parameter table rnd input = table input := by
  rw [plant, dite_eq_right]
  rintro ⟨message, hmessage⟩
  exact hinput message hmessage

/-- Swap the randomizer entries of a table with an independent randomizer table. -/
noncomputable def swapPair (prf : HashOutput) (parameter : PublicParameter)
    (pair : Eager.Table × RTable) : Eager.Table × RTable :=
  (plant prf parameter pair.1 pair.2, fun message => pair.1 (randIn prf parameter message))

theorem swapPair_involutive (prf : HashOutput) (parameter : PublicParameter) :
    Function.Involutive (swapPair prf parameter) := by
  rintro ⟨table, rnd⟩
  simp only [swapPair, plant_randIn, Prod.mk.injEq, and_true]
  funext input
  by_cases h : ∃ message : Message, input = randIn prf parameter message
  · obtain ⟨message, rfl⟩ := h
    rw [plant_randIn]
  · have hother : ∀ message, input ≠ randIn prf parameter message :=
      fun message heq => h ⟨message, heq⟩
    rw [plant_other _ _ _ _ _ hother, plant_other _ _ _ _ _ hother]

noncomputable local instance pairSampleable : SampleableType (Eager.Table × RTable) :=
  SampleableType.ofFintype _

/-- A uniform table is a uniform table with its randomizer entries replaced by an independent
uniform randomizer table. -/
theorem evalDist_table_split {β : Type} (prf : HashOutput) (parameter : PublicParameter)
    (F : Eager.Table → ProbComp β) :
    (($ᵗ Eager.Table : ProbComp Eager.Table) >>= F) =ᵈ (do
        let table ← ($ᵗ Eager.Table : ProbComp Eager.Table)
        let rnd ← ($ᵗ RTable : ProbComp RTable)
        F (plant prf parameter table rnd)) := by
  have hfst : (Prod.fst <$> ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))) =ᵈ
      ($ᵗ Eager.Table : ProbComp Eager.Table) := EvalDistEq.of_forall_prEvent_eq fun p => by
    rw [prEvent_map, SampleableType.prEvent_uniformSample_inst_irrel _
      (instSampleableTypeProd Eager.Table RTable)]
    exact SampleableType.prEvent_uniformSample_fst p
  have hswap : (swapPair prf parameter <$>
      ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable))) =ᵈ
      ($ᵗ (Eager.Table × RTable) : ProbComp (Eager.Table × RTable)) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective
      (swapPair_involutive prf parameter).bijective
  have hpair := Common.evalDist_independent_uniform_pair (α := Eager.Table) (β := RTable)
  refine (hfst.bind_left F).symm.trans ?_
  rw [bind_map_left]
  refine (hswap.bind_left (fun pair => F pair.1)).symm.trans ?_
  rw [bind_map_left]
  simp only [swapPair]
  refine (hpair.bind_left (fun pair => F (plant prf parameter pair.1 pair.2))).symm.trans ?_
  simp only [bind_assoc, pure_bind, EvalDistEq.refl]

/-! ### Splitting the randomizer table into base randomizers and step halves -/

/-- The step halves of a randomizer table. -/
def highsOf (rnd : RTable) : LTable := fun message => upperHash (rnd message)

/-- The step halves read back from a table are the kept parts of the given ones. -/
theorem highsOf_joinTable (lows highs : LTable) :
    highsOf (joinTable lows highs) = fun message => clipHigh (highs message) := by
  funext message
  exact upperHash_joinHalves _ _

theorem joinTable_clipHigh (lows highs : LTable) :
    joinTable lows (fun message => clipHigh (highs message)) = joinTable lows highs := by
  funext message
  exact joinHalves_clipHigh _ _

noncomputable local instance halvesSampleable : SampleableType (LTable × LTable) :=
  SampleableType.ofFintype _

/-- A map all of whose fibres have one size sends the uniform distribution to the uniform
distribution. -/
theorem map_uniformSample_evalDistEq_of_fiber {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    [Nonempty A] [SampleableType A] [SampleableType B] (g : A → B) {k : ℕ}
    (hk : ∀ b, (Finset.univ.filter fun a => g a = b).card = k) :
    g <$> ($ᵗ A : ProbComp A) =ᵈ ($ᵗ B : ProbComp B) := by
  have hfib : ∀ b, Fintype.card {a // g a = b} = k := fun b => by
    rw [Fintype.card_subtype]
    exact hk b
  have hk0 : 0 < k := by
    obtain ⟨a⟩ := ‹Nonempty A›
    rw [← hfib (g a)]
    exact Fintype.card_pos_iff.2 ⟨⟨a, rfl⟩⟩
  have : NeZero k := ⟨hk0.ne'⟩
  let : SampleableType (Fin k) := SampleableType.ofFintype (Fin k)
  let e : A ≃ B × Fin k := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight fun b => Fintype.equivFinOfCardEq (hfib b)).trans (Equiv.sigmaEquivProd B (Fin k)))
  have hg : g = Prod.fst ∘ e := funext fun _ => rfl
  have hsplit : e <$> ($ᵗ A : ProbComp A) =ᵈ ($ᵗ (B × Fin k) : ProbComp (B × Fin k)) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective
  rw [hg, comp_map]
  refine (hsplit.map Prod.fst).trans (EvalDistEq.of_forall_prEvent_eq fun p => ?_)
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_fst p

/-- Every randomizer table is the join of the same number of pairs of tables: its base randomizers
are read back, and so are its step halves up to the bits that a hash output drops. -/
theorem card_fiber_joinTable (rnd : RTable) :
    (Finset.univ.filter fun pair : LTable × LTable => joinTable pair.1 pair.2 = rnd).card =
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).card := by
  have h : (Finset.univ.filter fun pair : LTable × LTable => joinTable pair.1 pair.2 = rnd) =
      (Finset.univ.filter fun highs : LTable => ∀ message, clipHigh (highs message) = 0).map
        ⟨fun highs => ((fun message => truncateHash (rnd message)),
            (fun message => highs message + upperHash (rnd message))),
          fun left right heq => funext fun message => by
            have h := congrArg (· - upperHash (rnd message))
              (congrFun (congrArg Prod.snd heq) message)
            simpa only [BitVec.add_sub_cancel] using h⟩ := by
    ext pair
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    constructor
    · intro hpair
      have hjoin : ∀ message, joinHalves (pair.1 message) (pair.2 message) = rnd message :=
        fun message => congrFun hpair message
      refine ⟨fun message => pair.2 message - upperHash (rnd message), fun message => ?_, ?_⟩
      · rw [← clipHigh_add_eq_iff _ (upperHash (rnd message)), BitVec.sub_add_cancel,
          clipHigh_upperHash, ← hjoin message, upperHash_joinHalves]
      · refine Prod.ext (funext fun message => ?_) (funext fun message => ?_)
        · show truncateHash (rnd message) = pair.1 message
          rw [← hjoin message, truncateHash_joinHalves]
        · show pair.2 message - upperHash (rnd message) + upperHash (rnd message) = pair.2 message
          exact BitVec.sub_add_cancel _ _
    · rintro ⟨highs, hzero, rfl⟩
      funext message
      show joinHalves (truncateHash (rnd message)) (highs message + upperHash (rnd message)) =
        rnd message
      rw [← joinHalves_clipHigh, (clipHigh_add_eq_iff _ _).2 (hzero message), joinHalves_clipHigh,
        joinHalves_truncate]
  rw [h, Finset.card_map]

/-- A uniform randomizer table is a uniform table of step halves and an independent uniform table
of base randomizers. -/
theorem evalDist_rtable_split {β : Type} (F : RTable → ProbComp β) :
    (($ᵗ RTable : ProbComp RTable) >>= F) =ᵈ (do
        let highs ← ($ᵗ LTable : ProbComp LTable)
        let lows ← ($ᵗ LTable : ProbComp LTable)
        F (joinTable lows highs)) := by
  have hjoin : ((fun pair : LTable × LTable => joinTable pair.1 pair.2) <$>
      ($ᵗ (LTable × LTable) : ProbComp (LTable × LTable))) =ᵈ ($ᵗ RTable : ProbComp RTable) :=
    map_uniformSample_evalDistEq_of_fiber (fun pair : LTable × LTable => joinTable pair.1 pair.2)
      (fun rnd => card_fiber_joinTable rnd)
  have hpair := Common.evalDist_independent_uniform_pair (α := LTable) (β := LTable)
  refine (hjoin.bind_left F).symm.trans ?_
  rw [bind_map_left]
  refine (hpair.bind_left (fun pair => F (joinTable pair.1 pair.2))).symm.trans ?_
  simp only [bind_assoc, pure_bind]
  exact OracleComp.EvalDistEq.bind_bind_swap _ _ _

/-! ### One sample -/

theorem preparedCache_randomizer (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (prf : HashOutput) (parameter : PublicParameter) (message : Message) :
    preparedCache material seed answers (randomizerHashInput prf parameter message) = none := by
  rw [preparedCache_other material seed answers _ (fun position => ?_)]
  · rw [programCache_other ∅ seed material _ (fun h => ?_) (fun h => ?_) (fun position h => ?_)]
    · rfl
    · exact keySeedInput_ne_randomizerHashInput _ _ _ _ _ h.symm
    · exact keySeedInput_ne_randomizerHashInput _ _ _ _ _ h.symm
    · exact randomizerHashInput_ne_keygenHashInput _ _ _ _ _ _ h
  · refine randomizerHashInput_ne_tweakableHashInput _ _ _ _ _ ?_
    rw [List.length_flatMap]
    simp only [bytesLE_length, List.map_const', List.sum_replicate, smul_eq_mul]
    omega

theorem sampleFn_randomizer (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) (rnd : RTable) (message : Message) :
    sampleFn material seed answers (plant (prf material) (SeedModel.parameter material) table rnd)
      (randomizerHashInput (prf material) (SeedModel.parameter material) message) = rnd message := by
  unfold sampleFn extend
  rw [preparedCache_randomizer, Option.getD_none, dite_eq_left (randomizerHashInput_short _ _ _)]
  exact plant_randIn _ _ table rnd message

theorem sampleFn_plant_agree (material : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) (rnd : RTable) (input : HashInput) (hnot : ¬Marked seed (prf material) input) :
    sampleFn material seed answers (plant (prf material) (SeedModel.parameter material) table rnd) input =
      graphFn material answers table input := by
  rw [sampleFn_agree _ _ _ _ _ (fun h => hnot (Or.inl h))]
  unfold graphFn extend
  by_cases hshort : IsShort input
  · rw [dite_eq_left hshort, dite_eq_left hshort, plant_other (prf material) (SeedModel.parameter material) table rnd
      ⟨input, hshort⟩ fun message heq => hnot (Or.inr
        ⟨SeedModel.parameter material, message, (congrArg Subtype.val heq).symm⟩)]
  · rw [dite_eq_right hshort, dite_eq_right hshort]

/-! ### The whole game -/

theorem noRepeat_internalize_memoAdv (adversary : Adversary) :
    (Memo.memoAdv (internalize adversary)).NoRepeat := by
  rw [← Memo.internalize_memoAdv]
  exact ForsPotential.noRepeat_internalize_adversary _ (Memo.memoAdv_noRepeat adversary)

attribute [local irreducible] experiment sampleMasterSeed

end FORS.Security.Det
end

@[expose] public section

/-!
## The crate's algorithms make short queries only

Every hash input of the crate's key generation and signer (`RandomOracle.lean`) has at most
`Short.bound = 2086` bytes, as FORS's own (`Short.Seeded.Only.keygen`, `Det.Only.seededSign`).
-/

open OracleComp

namespace FORS.Crate

variable [Params]

open Concrete Security Security.Short

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

theorem Only.mapM {α β : Type} (φ : α → OracleComp HashSpec β) (h : ∀ a, Short.Only (φ a)) :
    ∀ l : List α, Short.Only (l.mapM φ)
  | [] => Short.Only.pure' _
  | a :: l => by
      rw [List.mapM_cons]
      exact Short.Only.bind (h a) fun _ =>
        Short.Only.bind (Only.mapM φ h l) fun _ => Short.Only.pure' _

theorem Only.merkleLevelsFrom (node : Nat → Nat → HashInput → OracleComp HashSpec Digest)
    (hnode : ∀ height j left right, Short.Only (node height j (nodePayload left right))) :
    ∀ remaining height below, Short.Only (merkleLevelsFrom node height below remaining)
  | 0, _, _ => Short.Only.pure' _
  | remaining + 1, height, below => by
      rw [Crate.merkleLevelsFrom]
      exact Short.Only.bind (Only.mapM _ (fun _ => hnode _ _ _ _) _) fun _ =>
        Short.Only.bind (Only.merkleLevelsFrom node hnode remaining _ _) fun _ => Short.Only.pure' _

theorem Only.expandKey (seed : MasterSeed) :
    Short.Only (expandKey seed : OracleComp HashSpec ExpandedKey) := by
  unfold Crate.expandKey
  exact Short.Only.bind (Short.Only.derivePrf seed) fun _ =>
    Short.Only.bind (Short.Only.derivePublicSeed seed) fun _ => Short.Only.pure' _

theorem Only.treeLevels (key : ExpandedKey) (lay : Layer) (tree : TreeIndex) :
    Short.Only (treeLevels key lay tree : OracleComp HashSpec (List (List Digest))) := by
  unfold Crate.treeLevels Crate.otsPublicLeaf merkleLevels
  exact Short.Only.bind (Only.mapM _ (fun _ => Short.Only.bind
      (Short.Seeded.Only.oneTimePublicKey _ _ _ _ _) fun _ => Short.Only.leafHash _ _ _ _ _) _)
    fun _ => Only.merkleLevelsFrom _ (fun _ _ _ _ => Short.Only.tweakableHash _ _ _
      (by rw [nodePayload_length]; omega)) _ _ _

theorem Only.keygenInternal (key : ExpandedKey) :
    Short.Only (keygenInternal key : OracleComp HashSpec (PublicKey × List (List Digest))) := by
  unfold Crate.keygenInternal
  exact Short.Only.bind (Only.treeLevels _ _ _) fun _ => Short.Only.pure' _

theorem Only.keygen (seed : MasterSeed) :
    Short.Only (keygen seed : OracleComp HashSpec (PublicKey × MasterSeed)) := by
  unfold Crate.keygen
  exact Short.Only.bind (Only.expandKey seed) fun _ =>
    Short.Only.bind (Only.keygenInternal _) fun _ => Short.Only.pure' _

theorem Only.forsTreeOpen (key : ExpandedKey) (index : Index) (κ : FTree) (leaf : FLeaf) :
    Short.Only (forsTreeOpen key index κ leaf : OracleComp HashSpec (Digest × TreeOpening)) := by
  unfold Crate.forsTreeOpen merkleLevels
  refine Short.Only.bind (Only.mapM _ (fun _ => Short.Only.deriveKey _ _ _) _) fun _ =>
    Short.Only.bind (Only.mapM _ (fun _ => Short.Only.forsLeafHash _ _ _ _ _) _) fun _ =>
      Short.Only.bind (Only.merkleLevelsFrom _ (fun _ _ _ _ => ?_) _ _ _) fun _ => Short.Only.pure' _
  unfold forsNodeHash
  split
  · exact Short.Only.tweakableHash _ _ _ (by rw [nodePayload_length]; omega)
  · exact Short.Only.pure' _

theorem Only.forsOpen (key : ExpandedKey) (index : Index) (leaves : FTree → FLeaf) :
    Short.Only (forsOpen key index leaves : OracleComp HashSpec (Digest × (FTree → TreeOpening))) := by
  unfold Crate.forsOpen
  exact Short.Only.bind (Short.Only.sequenceFin _ fun _ => Only.forsTreeOpen _ _ _ _) fun _ =>
    Short.Only.bind (Short.Only.forsPublicKey _ _ _) fun _ => Short.Only.pure' _

theorem Only.signLayer (key : ExpandedKey) (top : List (List Digest)) (index : Index) (lay : Layer)
    (message : Digest) :
    Short.Only (signLayer key top index lay message :
      OracleComp HashSpec (Option (LayerSignature lay × Digest))) := by
  unfold Crate.signLayer Crate.otsSign Seeded.otsSign
  refine Short.Only.bind (Short.Seeded.Only.otsSignFrom _ _ _ _ _ _ (shortMessage_root message) _ _)
    fun result => ?_
  rcases result with _ | result
  · exact Short.Only.pure' _
  · obtain ⟨counter, values⟩ := result
    dsimp only
    split
    · exact Short.Only.bind (Short.Only.pure' _) fun _ => Short.Only.pure' _
    · exact Short.Only.bind (Only.treeLevels _ _ _) fun _ => Short.Only.pure' _

theorem Only.prfMessage (secretPrfKey : HashOutput) (publicSeed : PublicParameter)
    (message : Message) :
    Short.Only (prfMessage secretPrfKey publicSeed message : OracleComp HashSpec Randomness) := by
  unfold Crate.prfMessage
  exact Short.Only.bind (Short.Only.query (Det.randomizerHashInput_short _ _ _)) fun _ =>
    Short.Only.pure' _

theorem Only.sign (seed : MasterSeed) (message : Message) :
    Short.Only (sign seed message : OracleComp HashSpec (Option Signature)) := by
  unfold Crate.sign Crate.signWithExpandedKey
  refine Short.Only.bind (Only.expandKey seed) fun key => ?_
  refine Short.Only.bind (Only.keygenInternal key) fun pair => ?_
  refine Short.Only.bind (Only.prfMessage _ _ _) fun randomizer => ?_
  refine Short.Only.bind (Short.Only.messageDigest _ _ _ _) fun digest => ?_
  refine Short.Only.bind (Only.forsOpen _ _ _) fun opened => ?_
  refine Short.Only.bind (Short.Only.sequenceThread
    (fun i state => Only.signLayer key pair.2 (digestIndex digest) i state) _)
    fun layers => ?_
  rcases layers with _ | layers <;> exact Short.Only.pure' _

end FORS.Crate
end

/-! ## Until hidden -/
@[expose] public section

/-! The fixed-function cost run of a hidden-row oracle agrees with the existing stopped
execution until the first ordinary query names a still-hidden canonical input. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open HiddenCost Stop GraphView HiddenGraph

attribute [local instance] Classical.propDecidable

section Generic

variable {D R A ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem stopped_map {α β : Type} (model : HiddenRows.Model D R A ι) (table : ι → Digest)
    (outside : D → R) (g : α → β) (computation : OracleComp (HiddenRows.SourceSpec D R ι) α)
    (known : HiddenReveal.Knowledge ι) :
    HiddenRows.stopped model table outside (g <$> computation) known =
      Option.map g <$> HiddenRows.stopped model table outside computation known := by
  induction computation using OracleComp.inductionOn generalizing known with
  | pure value => rfl
  | query_bind input next ih =>
      rw [map_bind]
      cases input with
      | inl draw =>
          rw [HiddenRows.stopped_private, HiddenRows.stopped_private, map_bind]
          exact congrArg (fun k => liftM (unifSpec.query draw) >>= k) (funext fun value => ih value known)
      | inr input => cases input with
        | inr coordinate =>
            rw [HiddenRows.stopped_reveal, HiddenRows.stopped_reveal]
            exact ih _ _
        | inl bytes =>
            rw [HiddenRows.stopped_hash, HiddenRows.stopped_hash]
            cases model.parse bytes with
            | none => exact ih _ known
            | some query =>
                dsimp only
                split_ifs
                · simp
                · exact ih _ _
                · exact ih _ _

theorem probEvent_stopOr_map {α β : Type} (g : α → β) (bad : β → Prop)
    (program : ProbComp (Option α)) :
    Pr{let x ← Option.map g <$> program}[(HiddenReveal.StopOr bad) x] =
      Pr{let x ← program}[(HiddenReveal.StopOr (bad ∘ g)) x] := by
  rw [prEvent_map]
  congr 1
  refine congrArg (· <$> program) (funext fun result => ?_)
  cases result <;> rfl

end Generic

variable {A : Type}

theorem erase_trace_query_bind {α : Type} (input : CostSpec.Domain)
    (next : CostSpec.Range input → OracleComp CostSpec α) :
    erase (trace (liftM (CostSpec.query input) >>= next)) =
      eraseQuery input >>= fun value =>
        (fun result => (result.1, recorded input ++ result.2)) <$>
          erase (trace (next value)) := by
  rw [trace_query_bind, erase, simulateQ_bind, simulateQ_spec_query]
  simp only [simulateQ_map]
  rfl

end FORS.Security.HiddenBridge
end

/-! ## Hidden oracle -/
@[expose] public section

/-! The seed-free graph oracle is the candidate hidden-row oracle: canonical WOTS chain rows and
FORS leaf rows read the coordinate table, every other input reads a structural cache over an
independent short-input table. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Eager

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- WOTS chain steps and FORS leaves are the hidden rows; every other position is structural. -/
def IsRowPosition : Position → Prop
  | .chain .. => True
  | .fleaf .. => True
  | _ => False

/-- The positions whose labels are fixed before the stopped experiment: all but the WOTS chain steps
(a FORS leaf's value is known, only its secret is hidden). -/
def IsPublicPosition : Position → Prop
  | .chain .. => False
  | _ => True

def structActive (parameter : PublicParameter) (position : Position) : Prop :=
  PrunedGraph.active parameter position ∧ ¬IsRowPosition position

noncomputable def structCache (material : Material) (answers : CanonicalGraphLabels) :
    QueryCache HashSpec :=
  programGraphCache (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (graphOrder (structActive (parameter material)))
    (labelsOf material answers) ∅

noncomputable def outsideFn (material : Material) (answers : CanonicalGraphLabels)
    (table : Eager.Table) : HashInput → HashOutput :=
  extend (structCache material answers) table

section Lookup

variable (parameter : PublicParameter)
  (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
  (ftsSecret : ForsSecrets) (labels : CanonicalGraphLabels)

theorem programGraphCache_empty_some (positions : List Position) (position : Position)
    (hmem : position ∈ positions) (bytes : HashInput)
    (heq : bytes = canonicalGraphInput parameter otsSecret ftsSecret position labels) :
    programGraphCache parameter otsSecret ftsSecret positions labels ∅ bytes = some (labels position) := by
  rw [heq]
  exact programGraphCache_label parameter otsSecret ftsSecret labels positions ∅ _ hmem

theorem programGraphCache_empty_none (positions : List Position) (bytes : HashInput)
    (hmiss : ∀ position ∈ positions,
      bytes ≠ canonicalGraphInput parameter otsSecret ftsSecret position labels) :
    programGraphCache parameter otsSecret ftsSecret positions labels ∅ bytes = none := by
  rw [programGraphCache_preserves_other parameter otsSecret ftsSecret labels positions ∅ bytes hmiss]
  rfl

end Lookup

/-- The seed-free oracle is the concrete hidden-row oracle. -/
theorem graphFn_eq_answer (material : Material) (answers : CanonicalGraphLabels)
    (table : Eager.Table) :
    graphFn material answers table =
      HiddenGraph.answer (parameter material) (candidateActive (parameter material))
        (graphCoordinates material answers) (highHalves (labelsOf material answers))
        (outsideFn material answers table) := by
  funext bytes
  set p := parameter material
  set ots := GraphCorrectness.materialOts material
  set fts := GraphCorrectness.materialFts material
  set labels := labelsOf material answers
  unfold HiddenGraph.answer
  cases hparse : parse p (candidateActive p) bytes with
  | none =>
      suffices hcache : graphCache material answers bytes = structCache material answers bytes by
        simp only [Option.elim_none, graphFn, outsideFn, extend, hcache]
      simp only [graphCache, structCache]
      by_cases hex : ∃ position ∈ graphOrder (PrunedGraph.active p),
          bytes = canonicalGraphInput p ots fts position labels
      · obtain ⟨position, hmem, heq⟩ := hex
        have hactive := (mem_graphOrder _ _).mp hmem
        by_cases hrow : IsRowPosition position
        · exfalso
          have hrow' : ∃ address : Address, address.position = position := by
            cases position with
            | chain lay tree leaf chainIdx step => exact ⟨.chain lay tree leaf chainIdx step, rfl⟩
            | fleaf index κ leaf => exact ⟨.fleaf index κ leaf, rfl⟩
            | _ => exact hrow.elim
          obtain ⟨address, rfl⟩ := hrow'
          have hp := parse_input p (candidateActive p)
            (address, coordinates ots fts labels address.inputCoordinate) hactive
          rw [coordinates_input, ← heq, hparse] at hp
          cases hp
        · have hstruct : position ∈ graphOrder (structActive p) :=
            (mem_graphOrder _ _).mpr ⟨hactive, hrow⟩
          rw [programGraphCache_empty_some p ots fts labels _ position hmem bytes heq,
            programGraphCache_empty_some p ots fts labels _ position hstruct bytes heq]
      · push Not at hex
        rw [programGraphCache_empty_none p ots fts labels _ bytes hex,
          programGraphCache_empty_none p ots fts labels _ bytes (fun position hmem =>
            hex position ((mem_graphOrder _ _).mpr ((mem_graphOrder _ _).mp hmem).1))]
  | some query =>
      obtain ⟨address, value⟩ := query
      have hq := (parse_some_iff p (candidateActive p) bytes (address, value)).mp hparse
      obtain ⟨rfl, hactive⟩ := hq
      simp only [Option.elim_some]
      have hmem : address.position ∈ graphOrder (PrunedGraph.active p) :=
        (mem_graphOrder _ _).mpr hactive
      split_ifs with hvalue
      · simp only [graphFn, extend, graphCache]
        rw [programGraphCache_row_lookup p ots fts labels _ ∅ address hmem value,
          ite_eq_left (show value = coordinates ots fts labels address.inputCoordinate from hvalue)]
        change labels address.position = Prefix.combine (coordinates ots fts labels address.outputCoordinate)
          (highHalves labels address)
        rw [coordinates_outgoing]
        exact (Prefix.combine_split _).symm
      · simp only [graphFn, outsideFn, extend, graphCache, structCache]
        rw [programGraphCache_row_miss p ots fts labels _ ∅ address value hvalue,
          programGraphCache_row_miss p ots fts labels _ ∅ address value hvalue]

/-! ### Independence of the hidden coordinates -/

/-- Coordinates fixed before the stopped experiment: WOTS chain endpoints, FORS leaf values, and
every coordinate at a pruned-away leaf. Only these are read outside the hidden rows. -/
def KnownCoordinate (parameter : PublicParameter) : Coordinate → Prop
  | .chain lay tree leaf _ position => position.val = chainLength - 1 ∨ ¬PrunedGraph.KeyActive parameter lay tree leaf
  | .fors _ _ _ position => position.val = 1

noncomputable local instance hiddenSampleCellDecEq : DecidableEq SampleCell := Classical.decEq _

theorem coordinateAtCell_of_cell {coordinate : Coordinate} {cell : SampleCell}
    (h : coordinateCell coordinate = cell) : coordinateAtCell cell = some coordinate := by
  rw [← h, coordinateAtCell_cell]

/-- A sample cell all of whose coordinates are known. -/
def CellKnown (parameter : PublicParameter) (cell : SampleCell) : Prop :=
  ∀ coordinate, coordinateCell coordinate = cell → KnownCoordinate parameter coordinate

theorem cellKnown_of_none (parameter : PublicParameter) (cell : SampleCell)
    (h : coordinateAtCell cell = none) : CellKnown parameter cell := by
  intro coordinate hcell
  rw [coordinateAtCell_of_cell hcell] at h
  cases h

theorem cellKnown_struct (parameter : PublicParameter) (position : Position)
    (hrow : ¬IsRowPosition position) : CellKnown parameter (.inr position) := by
  apply cellKnown_of_none
  cases position <;> first | rfl | exact (hrow trivial).elim

theorem cellKnown_last (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) :
    CellKnown parameter (.inr (.chain lay tree leaf chainIdx Position.lastChainStep)) := by
  intro coordinate hcell
  have h := coordinateAtCell_of_cell hcell
  simp only [coordinateAtCell, Option.some.injEq] at h
  subst coordinate
  left
  simp [Position.lastChainStep, chainLength, winternitzBits]

theorem cellKnown_fleaf (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf) :
    CellKnown parameter (.inr (.fleaf index κ leaf)) := by
  intro coordinate hcell
  have h := coordinateAtCell_of_cell hcell
  simp only [coordinateAtCell, Option.some.injEq] at h
  subst coordinate
  rfl

theorem cellKnown_public (parameter : PublicParameter) (position : Position)
    (hpublic : IsPublicPosition position) : CellKnown parameter (.inr position) := by
  cases position with
  | chain => exact hpublic.elim
  | fleaf index κ leaf => exact cellKnown_fleaf parameter index κ leaf
  | _ => exact cellKnown_struct parameter _ (fun h => h)

theorem cellKnown_surrogate (parameter : PublicParameter) (level : Fin maxLayerHeight) :
    CellKnown parameter (.inl (.inr (.inr level))) :=
  cellKnown_of_none parameter _ rfl

/-- Every child of a structural position has a known cell. -/
theorem cellKnown_children (parameter : PublicParameter) (position : Position)
    (hrow : ¬IsRowPosition position) (child : Position) (hchild : child ∈ position.children) :
    CellKnown parameter (.inr child) := by
  cases position with
  | chain => exact (hrow trivial).elim
  | fleaf => exact (hrow trivial).elim
  | leaf lay tree leaf =>
      simp only [Position.children, List.mem_ofFn] at hchild
      obtain ⟨chainIdx, rfl⟩ := hchild
      exact cellKnown_last parameter lay tree leaf chainIdx
  | node lay tree level nodeIdx =>
      simp only [Position.children] at hchild
      split_ifs at hchild <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild <;>
        rcases hchild with rfl | rfl <;> exact cellKnown_struct parameter _ (fun h => h)
  | fnode index κ level nd =>
      simp only [Position.children] at hchild
      split_ifs at hchild <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild <;>
        rcases hchild with rfl | rfl <;> exact cellKnown_public parameter _ trivial
  | froots index =>
      simp only [Position.children, List.mem_ofFn] at hchild
      obtain ⟨κ, rfl⟩ := hchild
      exact cellKnown_public parameter _ trivial

section Split

variable (parameterOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

/-- `SK.prf` is fixed: the seed-free run never reads it (the `rfl` in `evalDist_seedFree_completion`
and the `hprog` step of `AdvCount.budgetedWinAdv_le_seedFreeH`). -/
noncomputable def splitMaterial (lows : HiddenGraph.Table) : Material :=
  ((parameterOutput, 0), joinedSecrets (assemble lows highs remaining))

noncomputable def splitAnswers (lows : HiddenGraph.Table) : CanonicalGraphLabels :=
  joinedLabels (assemble lows highs remaining)

theorem assemble_agree (parameter : PublicParameter) (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate parameter coordinate → lows coordinate = lows' coordinate)
    (cell : SampleCell) (hcell : CellKnown parameter cell) :
    assemble lows highs remaining cell = assemble lows' highs remaining cell := by
  by_cases hrange : ∃ coordinate, coordinateCell coordinate = cell
  · obtain ⟨coordinate, rfl⟩ := hrange
    rw [assemble_coordinate, assemble_coordinate, hagree coordinate (hcell coordinate rfl)]
  · push Not at hrange
    have hout : cell ∉ Set.range coordinateCell := by
      rintro ⟨coordinate, hc⟩
      exact hrange coordinate hc
    exact (assemble_remaining lows highs remaining ⟨cell, hout⟩).trans
      (assemble_remaining lows' highs remaining ⟨cell, hout⟩).symm

theorem splitMaterial_parameter (lows : HiddenGraph.Table) :
    parameter (splitMaterial parameterOutput highs remaining lows) = truncateHash parameterOutput := rfl

theorem labelsOf_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
      lows coordinate = lows' coordinate)
    (position : Position) (hcell : CellKnown (truncateHash parameterOutput) (.inr position)) :
    labelsOf (splitMaterial parameterOutput highs remaining lows)
        (splitAnswers highs remaining lows) position =
      labelsOf (splitMaterial parameterOutput highs remaining lows')
        (splitAnswers highs remaining lows') position := by
  have hsurrogates : GraphCorrectness.materialSurrogates (splitMaterial parameterOutput highs remaining lows) =
      GraphCorrectness.materialSurrogates (splitMaterial parameterOutput highs remaining lows') := by
    funext level
    exact congrArg truncateHash (assemble_agree highs remaining _ lows lows' hagree _
      (cellKnown_surrogate _ level))
  simp only [labelsOf, completedLabels, splitMaterial_parameter, hsurrogates]
  split
  · exact assemble_agree highs remaining _ lows lows' hagree _ hcell
  · exact rfl

end Split

theorem programGraphCache_congr (parameter : PublicParameter)
    (otsSecret otsSecret' : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret ftsSecret' : ForsSecrets) (positions : List Position)
    (labels labels' : CanonicalGraphLabels) (cache : QueryCache HashSpec)
    (h : ∀ position ∈ positions,
      canonicalGraphInput parameter otsSecret ftsSecret position labels =
        canonicalGraphInput parameter otsSecret' ftsSecret' position labels' ∧
      labels position = labels' position) :
    programGraphCache parameter otsSecret ftsSecret positions labels cache =
      programGraphCache parameter otsSecret' ftsSecret' positions labels' cache := by
  induction positions generalizing cache with
  | nil => rfl
  | cons first rest ih =>
      obtain ⟨hinput, hlabel⟩ := h first List.mem_cons_self
      change programGraphCache parameter otsSecret ftsSecret rest labels
          (cache.cacheQuery (canonicalGraphInput parameter otsSecret ftsSecret first labels) (labels first)) =
        programGraphCache parameter otsSecret' ftsSecret' rest labels'
          (cache.cacheQuery (canonicalGraphInput parameter otsSecret' ftsSecret' first labels') (labels' first))
      rw [hinput, hlabel]
      exact ih _ (fun position hp => h position (List.mem_cons_of_mem _ hp))

theorem canonicalGraphInput_struct (parameter : PublicParameter)
    (otsSecret otsSecret' : Layer → TreeIndex → LeafIndex → ChainIndex → Digest)
    (ftsSecret ftsSecret' : ForsSecrets) (position : Position)
    (labels labels' : CanonicalGraphLabels) (hrow : ¬IsRowPosition position)
    (hchildren : ∀ child ∈ position.children, labels child = labels' child) :
    canonicalGraphInput parameter otsSecret ftsSecret position labels =
      canonicalGraphInput parameter otsSecret' ftsSecret' position labels' := by
  have hmap := List.map_congr_left (f := fun child => truncateHash (labels child))
    (g := fun child => truncateHash (labels' child))
    (fun child hchild => congrArg truncateHash (hchildren child hchild))
  unfold canonicalGraphInput
  congr 2
  cases position with
  | chain => exact (hrow trivial).elim
  | fleaf => exact (hrow trivial).elim
  | _ => exact hmap

section Split

variable (parameterOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

theorem structCache_agree (lows lows' : HiddenGraph.Table)
    (hagree : ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
      lows coordinate = lows' coordinate) :
    structCache (splitMaterial parameterOutput highs remaining lows) (splitAnswers highs remaining lows) =
      structCache (splitMaterial parameterOutput highs remaining lows') (splitAnswers highs remaining lows') := by
  unfold structCache
  rw [splitMaterial_parameter, splitMaterial_parameter]
  apply programGraphCache_congr
  intro position hmem
  have hrow := ((mem_graphOrder _ _).mp hmem).2
  refine ⟨canonicalGraphInput_struct _ _ _ _ _ _ _ _ hrow fun child hchild => ?_, ?_⟩
  · exact labelsOf_agree parameterOutput highs remaining lows lows' hagree child
      (cellKnown_children _ position hrow child hchild)
  · exact labelsOf_agree parameterOutput highs remaining lows lows' hagree position
      (cellKnown_struct _ position hrow)

theorem publicData_congr (labels labels' : CanonicalGraphLabels) (steps : Message → Randomness)
    (h : ∀ position, IsPublicPosition position → labels position = labels' position) :
    GraphView.publicData labels steps = GraphView.publicData labels' steps := by
  have htree : ∀ lay tree level hlevel index,
      labels (GraphCorrectness.treePosition lay tree level hlevel index) =
        labels' (GraphCorrectness.treePosition lay tree level hlevel index) := by
    intro lay tree level hlevel index
    apply h
    cases level <;> simp [GraphCorrectness.treePosition, IsPublicPosition]
  have hfors : ∀ index κ level hlevel nd,
      labels (GraphCorrectness.forsPosition index κ level hlevel nd) =
        labels' (GraphCorrectness.forsPosition index κ level hlevel nd) := by
    intro index κ level hlevel nd
    apply h
    cases level <;> simp [GraphCorrectness.forsPosition, IsPublicPosition]
  unfold GraphView.publicData
  congr 1
  · rw [htree]
  · funext index
    unfold GraphCorrectness.keyLabels
    rw [h (.froots index) trivial]
  · funext lay tree
    rw [htree]
  · funext lay tree leaf level
    rw [htree]
  · funext index κ leaf level
    rw [hfors]

theorem publicData_agree (lows lows' : HiddenGraph.Table) (steps : Message → Randomness)
    (hagree : ∀ coordinate, KnownCoordinate (truncateHash parameterOutput) coordinate →
      lows coordinate = lows' coordinate) :
    GraphView.publicData (labelsOf (splitMaterial parameterOutput highs remaining lows)
      (splitAnswers highs remaining lows)) steps =
    GraphView.publicData (labelsOf (splitMaterial parameterOutput highs remaining lows')
      (splitAnswers highs remaining lows')) steps :=
  publicData_congr _ _ steps fun position hpublic =>
    labelsOf_agree parameterOutput highs remaining lows lows' hagree position
      (cellKnown_public _ position hpublic)

theorem highHalves_split (lows : HiddenGraph.Table) (address : Address)
    (hactive : candidateActive (truncateHash parameterOutput) address) :
    highHalves (labelsOf (splitMaterial parameterOutput highs remaining lows)
      (splitAnswers highs remaining lows)) address = highs address.outputCoordinate := by
  unfold labelsOf
  rw [splitMaterial_parameter, completed_row_high _ _ _ address hactive]
  exact highHalves_assemble lows highs remaining address

end Split

theorem answer_congr_high (parameter : PublicParameter) (active : Address → Prop)
    (table : HiddenGraph.Table) (high high' : Address → Prefix.High) (outside : HashInput → HashOutput)
    (h : ∀ address, active address → high address = high' address) :
    HiddenGraph.answer parameter active table high outside =
      HiddenGraph.answer parameter active table high' outside := by
  funext bytes
  unfold HiddenGraph.answer
  cases hparse : parse parameter active bytes with
  | none => rfl
  | some query =>
      have hactive := ((parse_some_iff parameter active bytes query).mp hparse).2
      simp only [Option.elim_some, h query.1 hactive]

/-! ### The coordinate table as a completion of the known coordinates -/

/-- Chain coordinates above a pruned-away leaf's secret are masked to zero by preparation. -/
def Masked (parameter : PublicParameter) : Coordinate → Prop
  | .chain lay tree leaf _ position => position.val ≠ 0 ∧ ¬PrunedGraph.KeyActive parameter lay tree leaf
  | _ => False

theorem known_of_masked (parameter : PublicParameter) (coordinate : Coordinate)
    (h : Masked parameter coordinate) : KnownCoordinate parameter coordinate := by
  cases coordinate with
  | chain lay tree leaf chainIdx position => exact Or.inr h.2
  | fors => exact h.elim

noncomputable def masked (parameter : PublicParameter) (lows : HiddenGraph.Table) : HiddenGraph.Table :=
  fun coordinate => if Masked parameter coordinate then 0 else lows coordinate

/-- Known coordinates hold the fixed table; all others come from the fresh table. -/
noncomputable def mix (parameter : PublicParameter) (fixed fresh : HiddenGraph.Table) : HiddenGraph.Table :=
  fun coordinate => if KnownCoordinate parameter coordinate then fixed coordinate else fresh coordinate

noncomputable def knownOf (parameter : PublicParameter) (fixed : HiddenGraph.Table) :
    HiddenReveal.Knowledge Coordinate :=
  QueryCache.ofFn fun coordinate => if KnownCoordinate parameter coordinate then some (masked parameter fixed coordinate)
    else none

theorem mix_known (parameter : PublicParameter) (fixed fresh : HiddenGraph.Table) (coordinate : Coordinate)
    (h : KnownCoordinate parameter coordinate) : mix parameter fixed fresh coordinate = fixed coordinate := by
  simp [mix, h]

theorem masked_mix (parameter : PublicParameter) (fixed fresh : HiddenGraph.Table) :
    masked parameter (mix parameter fixed fresh) = tableExtending (knownOf parameter fixed) fresh := by
  funext coordinate
  simp only [masked, mix, tableExtending, knownOf, QueryCache.ofFn_apply]
  by_cases hknown : KnownCoordinate parameter coordinate
  · simp [hknown]
  · have hmask : ¬Masked parameter coordinate := fun h => hknown (known_of_masked _ _ h)
    simp [hknown, hmask]

section Split

variable (parameterOutput : HashOutput) (highs : CoordinateHighs) (remaining : RemainingOutputs)

theorem graphCoordinates_split (lows : HiddenGraph.Table) :
    graphCoordinates (splitMaterial parameterOutput highs remaining lows) (splitAnswers highs remaining lows) =
      masked (truncateHash parameterOutput) lows := by
  funext coordinate
  have hcoord := congrFun (coordinates_assemble lows highs remaining) coordinate
  unfold graphCoordinates masked labelsOf
  rw [splitMaterial_parameter]
  cases coordinate with
  | chain lay tree leaf chainIdx position =>
      by_cases hzero : position.val = 0
      · have hm : ¬Masked (truncateHash parameterOutput) (.chain lay tree leaf chainIdx position) :=
          fun h => h.1 hzero
        rw [ite_eq_right hm, ← hcoord]
        simp only [HiddenGraph.coordinates, dite_eq_left hzero]
        rfl
      · by_cases hland : PrunedGraph.KeyActive (truncateHash parameterOutput) lay tree leaf
        · have hm : ¬Masked (truncateHash parameterOutput) (.chain lay tree leaf chainIdx position) :=
            fun h => h.2 hland
          rw [ite_eq_right hm, ← hcoord]
          simp only [HiddenGraph.coordinates, dite_eq_right hzero]
          rw [completed_active_label _ _ _ _ hland]
          rfl
        · have hm : Masked (truncateHash parameterOutput) (.chain lay tree leaf chainIdx position) :=
            ⟨hzero, hland⟩
          rw [ite_eq_left hm]
          simp only [HiddenGraph.coordinates, dite_eq_right hzero, completedLabels]
          rw [ite_eq_right (fun hmem => hland ((mem_graphOrder _ _).mp hmem))]
          simp only [PrunedGraph.initialLabels, PrunedGraph.boundary]
          rfl
  | fors index κ leaf position =>
      rw [ite_eq_right (show ¬Masked (truncateHash parameterOutput) (.fors index κ leaf position) from
        fun h => h), ← hcoord]
      by_cases hzero : position.val = 0
      · simp only [HiddenGraph.coordinates, ite_eq_left hzero]
        rfl
      · simp only [HiddenGraph.coordinates, ite_eq_right hzero]
        rw [completed_active_label _ _ _ _ trivial]
        rfl

theorem mix_agree (fixed fresh : HiddenGraph.Table) (coordinate : Coordinate)
    (h : KnownCoordinate (truncateHash parameterOutput) coordinate) :
    mix (truncateHash parameterOutput) fixed fresh coordinate = fixed coordinate :=
  mix_known _ fixed fresh coordinate h

end Split

end FORS.Security.HiddenBridge
end

/-! ## Resample -/
@[expose] public section

/-! Resampling the hidden coordinates: the seed-free experiment is an average, over every
public and structural sample, of the hidden-row run whose coordinate table is an exact
uniform completion of the known coordinates. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Completeness SeedModel Graph Assembly Reduce HiddenGraph
open UniformTableSplit

attribute [local instance] Classical.propDecidable

/-- Swapping the known parts of two tables is an involution. -/
noncomputable def swapKnown (parameter : PublicParameter) (pair : HiddenGraph.Table × HiddenGraph.Table) :
    HiddenGraph.Table × HiddenGraph.Table :=
  (mix parameter pair.1 pair.2, mix parameter pair.2 pair.1)

theorem swapKnown_involutive (parameter : PublicParameter) :
    Function.Involutive (swapKnown parameter) := by
  intro pair
  apply Prod.ext <;> funext coordinate <;>
    by_cases h : KnownCoordinate parameter coordinate <;> simp [swapKnown, mix, h]

theorem uniform_map_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (Cslib.Probability.PMF.uniformOfFintype (α × β)).map Prod.fst = Cslib.Probability.PMF.uniformOfFintype α := by
  rw [uniform_product, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have hconst : ∀ a : α, PMF.map (fun _ : β => a) (Cslib.Probability.PMF.uniformOfFintype β) = PMF.pure a :=
    fun a => PMF.map_const _ a
  simp only [hconst]
  exact PMF.bind_pure _

theorem uniform_mix (parameter : PublicParameter) :
    (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).bind (fun fixed =>
      (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).map (mix parameter fixed)) =
      Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table := by
  have hpair : (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).bind (fun fixed =>
      (Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table).map (mix parameter fixed)) =
      ((Cslib.Probability.PMF.uniformOfFintype (HiddenGraph.Table × HiddenGraph.Table)).map (swapKnown parameter)).map
        Prod.fst := by
    rw [PMF.map_comp, uniform_product, PMF.map_bind]
    simp only [PMF.map_comp, Function.comp_def, swapKnown]
  rw [hpair, Cslib.Probability.PMF.uniformOfFintype_map_of_bijective _ (swapKnown_involutive parameter).bijective,
    uniform_map_fst]

theorem evalDist_uniform_congr {α : Type} [Fintype α] [Nonempty α] (left right : SampleableType α) :
    (@uniformSample α left : ProbComp α) =ᵈ (@uniformSample α right : ProbComp α) := by
  exact EvalDistEq.of_forall_prEvent_eq fun p => SampleableType.prEvent_uniformSample_inst_irrel left right p

noncomputable local instance sampleCellFintypeInst : Fintype SampleCell := sampleCellFintype
noncomputable local instance sampleCellDecEq : DecidableEq SampleCell := Classical.decEq _
noncomputable local instance hiddenTableSampleable : SampleableType HiddenGraph.Table :=
  SampleableType.ofFintype _
noncomputable local instance highsSampleable : SampleableType CoordinateHighs := SampleableType.ofFintype _
noncomputable local instance remainingSampleable : SampleableType RemainingOutputs :=
  SampleableType.ofFintype _

theorem evalDist_mix (parameter : PublicParameter) :
    (($ᵗ HiddenGraph.Table) >>= fun fixed => mix parameter fixed <$> ($ᵗ HiddenGraph.Table)) =ᵈ ($ᵗ HiddenGraph.Table : ProbComp HiddenGraph.Table) := by
  have hu := HiddenGraph.uniformSample_evalDistEq_pmf HiddenGraph.Table
  refine (hu.bind fun fixed => hu.map (mix parameter fixed)).trans ?_
  rw [show ((Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table) >>= fun fixed =>
      mix parameter fixed <$> Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table) =
        Cslib.Probability.PMF.uniformOfFintype HiddenGraph.Table from uniform_mix parameter]
  exact hu.symm

theorem evalDist_mix_bind {β : Type} (parameter : PublicParameter) (next : HiddenGraph.Table → ProbComp β) :
    (($ᵗ HiddenGraph.Table) >>= next) =ᵈ (($ᵗ HiddenGraph.Table) >>= fun fixed => ($ᵗ HiddenGraph.Table) >>= fun fresh =>
        next (mix parameter fixed fresh)) := by
  have h := (evalDist_mix parameter).bind_left next
  simp only [bind_assoc, bind_map_left] at h
  exact h.symm

theorem evalDist_completion_bind {β : Type} (known : HiddenReveal.Knowledge Coordinate)
    (next : HiddenGraph.Table → ProbComp β) :
    (HiddenReveal.completion known >>= next) =ᵈ (($ᵗ HiddenGraph.Table) >>= fun fresh => next (tableExtending known fresh)) := by
  unfold HiddenReveal.completion
  refine (Eager.evalDist_map_bind' _ _ _).trans ?_
  exact (evalDist_uniform_congr HiddenReveal.tableSampleable hiddenTableSampleable).bind_left _

theorem probEvent_bind_mono_support {α β γ : Type} (p : ProbComp α) (k₁ : α → ProbComp β)
    (k₂ : α → ProbComp γ) (event₁ : β → Prop) (event₂ : γ → Prop)
    (h : ∀ a ∈ support p, Pr{let x ← k₁ a}[event₁ x] ≤ Pr{let x ← k₂ a}[event₂ x]) :
    Pr{let x ← p >>= k₁}[event₁ x] ≤ Pr{let x ← p >>= k₂}[event₂ x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support p
  · exact mul_le_mul' le_rfl (h a ha)
  · rw [(prEvent_eq_zero_of_not_mem_support _) ha]
    simp

/-- The row model of one sample: high halves are the independent sampled ones. -/
noncomputable def sampleModel (parameterOutput : HashOutput) (highs : CoordinateHighs) :
    HiddenRows.Model HashInput HashOutput Address Coordinate :=
  rowModel (truncateHash parameterOutput) (candidateActive (truncateHash parameterOutput))
    (fun address => highs address.outputCoordinate)

end FORS.Security.HiddenBridge
end

/-! ## Outside table -/
@[expose] public section

/-! Inside the stopped hidden-row execution, a uniformly sampled outside table over the short
inputs is exactly the lazy outside random oracle started from the structural cache. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Eager Short

attribute [local instance] Classical.propDecidable
noncomputable local instance lazyCoordinateDecEq : DecidableEq HiddenGraph.Coordinate :=
  Classical.decEq _
noncomputable local instance lazyInputDecEq : DecidableEq HashInput := Classical.decEq _

/-- Ordinary source queries are all short. -/
def LongSource {ι : Type} : (HiddenRows.SourceSpec HashInput HashOutput ι).Domain → Prop
  | .inr (.inl bytes) => ¬IsShort bytes
  | _ => False

abbrev OnlyShort {ι α : Type} (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput ι) α) :
    Prop :=
  computation.IsQueryBoundP LongSource 0

section Lazy

variable {A : Type} (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
  (table : HiddenGraph.Table)

theorem outside_stopped_private {α : Type} (draw : unifSpec.Domain)
    (next : unifSpec.Range draw → OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec) :
    HiddenOutside.stopped model table
      (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query (.inl draw)) >>= next)
      known cache =
      liftM (unifSpec.query draw) >>= fun value => HiddenOutside.stopped model table (next value) known cache := by
  unfold HiddenOutside.stopped
  rw [OracleComp.construct_query_bind]
  rfl

theorem outside_stopped_reveal {α : Type} (coordinate : HiddenGraph.Coordinate)
    (next : Digest → OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec) :
    HiddenOutside.stopped model table
      (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
        (.inr (.inr coordinate))) >>= next) known cache =
      HiddenOutside.stopped model table (next (table coordinate))
        (known.cacheQuery coordinate (table coordinate)) cache := by
  unfold HiddenOutside.stopped
  rw [OracleComp.construct_query_bind]
  rfl

theorem outside_stopped_hash {α : Type} (bytes : HashInput)
    (next : HashOutput → OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec) :
    HiddenOutside.stopped model table
      (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
        (.inr (.inl bytes))) >>= next) known cache =
      (let ordinary := HiddenOutside.outsideRead bytes cache >>= fun result =>
          HiddenOutside.stopped model table (next result.1) known result.2
      match model.parse bytes with
      | none => ordinary
      | some query =>
          if known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1) then
            pure none
          else if query.2 = table (model.incoming query.1) then
            HiddenOutside.stopped model table (next (model.combine query.1 (table (model.outgoing query.1))))
              (known.cacheQuery (model.outgoing query.1) (table (model.outgoing query.1))) cache
          else ordinary) := by
  unfold HiddenOutside.stopped
  rw [OracleComp.construct_query_bind]
  rfl

theorem rows_answer_none (outside : HashInput → HashOutput) (bytes : HashInput)
    (h : model.parse bytes = none) : HiddenRows.answer model table outside bytes = outside bytes := by
  simp [HiddenRows.answer, h]

theorem rows_answer_match (outside : HashInput → HashOutput) (bytes : HashInput)
    (query : A × Digest) (h : model.parse bytes = some query)
    (hmatch : query.2 = table (model.incoming query.1)) :
    HiddenRows.answer model table outside bytes =
      model.combine query.1 (table (model.outgoing query.1)) := by
  simp [HiddenRows.answer, h, hmatch]

theorem rows_answer_miss (outside : HashInput → HashOutput) (bytes : HashInput)
    (query : A × Digest) (h : model.parse bytes = some query)
    (hmiss : ¬query.2 = table (model.incoming query.1)) :
    HiddenRows.answer model table outside bytes = outside bytes := by
  simp [HiddenRows.answer, h, hmiss]

omit model table in
theorem extend_cacheQuery' (cache : QueryCache HashSpec) (outside : Eager.Table) {bytes : HashInput}
    (h : IsShort bytes) (hnone : cache bytes = none) (answer : HashOutput) :
    extend (cache.cacheQuery bytes answer) outside =
      extend cache (Function.update outside ⟨bytes, h⟩ answer) := by
  funext query
  by_cases hq : query = bytes
  · subst query
    simp [extend, h, QueryCache.cacheQuery_self, hnone]
  · simp only [extend, QueryCache.cacheQuery_of_ne _ _ hq]
    split
    · rename_i hshort
      rw [Function.update_of_ne (fun heq => hq (congrArg Subtype.val heq))]
    · rfl

omit model table in
theorem extend_update_self (cache : QueryCache HashSpec) (outside : Eager.Table) {bytes : HashInput}
    (h : IsShort bytes) (hnone : cache bytes = none) (answer : HashOutput) :
    extend cache (Function.update outside ⟨bytes, h⟩ answer) bytes = answer := by
  simp [extend, hnone, h]

/-- One ordinary query answered by the sampled outside table is one lazy outside read. -/
theorem evalDist_ordinary_step {α : Type} (bytes : HashInput) (hshort : IsShort bytes)
    (next : HashOutput → OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec)
    (ih : ∀ answer (cache' : QueryCache HashSpec),
      (($ᵗ Eager.Table) >>= fun outside =>
        HiddenRows.stopped model table (extend cache' outside) (next answer) known) =ᵈ (Option.map Prod.fst <$> HiddenOutside.stopped model table (next answer) known cache')) :
    (($ᵗ Eager.Table) >>= fun outside =>
        HiddenRows.stopped model table (extend cache outside) (next (extend cache outside bytes)) known) =ᵈ (Option.map Prod.fst <$> (HiddenOutside.outsideRead bytes cache >>= fun result =>
        HiddenOutside.stopped model table (next result.1) known result.2)) := by
  cases hc : cache bytes with
  | some answer =>
      have hext : ∀ outside, extend cache outside bytes = answer := fun outside => by simp [extend, hc]
      simp only [hext]
      rw [HiddenOutside.outsideRead, QueryImpl.withCaching_run_some _ hc, pure_bind]
      exact ih answer cache
  | none =>
      rw [HiddenOutside.outsideRead, QueryImpl.withCaching_run_none _ hc, bind_map_left, map_bind]
      let ψ : Eager.Table → ProbComp (Option α) := fun outside =>
        HiddenRows.stopped model table (extend cache outside) (next (extend cache outside bytes)) known
      have hupdate : ∀ (answer : HashOutput) (outside : Eager.Table),
          ψ (Function.update outside ⟨bytes, hshort⟩ answer) =
            HiddenRows.stopped model table (extend (cache.cacheQuery bytes answer) outside) (next answer) known := by
        intro answer outside
        simp only [ψ, extend_update_self cache outside hshort hc answer,
          extend_cacheQuery' cache outside hshort hc answer]
      change ($ᵗ Eager.Table) >>= ψ =ᵈ _
      have hassoc : (($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer => ($ᵗ Eager.Table) >>=
            fun outside => pure (Function.update outside ⟨bytes, hshort⟩ answer)) >>= ψ =
          ($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer => ($ᵗ Eager.Table) >>= fun outside =>
            HiddenRows.stopped model table (extend (cache.cacheQuery bytes answer) outside) (next answer) known := by
        simp only [bind_assoc, pure_bind, hupdate]
      refine ((uniformSample_bind_update_evalDistEq (D := ShortIn) (R := HashOutput)
        ⟨bytes, hshort⟩).bind_left ψ).symm.trans ?_
      rw [hassoc]
      exact EvalDistEq.bind_right _ fun answer => ih answer _

/-- **Eager to lazy outside oracle** inside the stopped execution of a short-only program. -/
theorem evalDist_stopped_lazy {α : Type}
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (hshort : OnlyShort computation) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate)
    (cache : QueryCache HashSpec) :
    (($ᵗ Eager.Table) >>= fun outside =>
        HiddenRows.stopped model table (extend cache outside) computation known) =ᵈ (Option.map Prod.fst <$> HiddenOutside.stopped model table computation known cache) := by
  induction computation using OracleComp.inductionOn generalizing known cache with
  | pure value =>
      rw [HiddenOutside.stopped_pure]
      change ($ᵗ Eager.Table) >>= (fun _ => (pure (some value) : ProbComp _)) =ᵈ
        Option.map Prod.fst <$> (pure (some (value, cache)) : ProbComp _)
      rw [map_pure]
      exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind input next ih =>
      rw [OnlyShort, isQueryBoundP_query_bind_iff] at hshort
      have hnext : ∀ answer, OnlyShort (next answer) := fun answer => by
        have := hshort.2 answer
        split at this <;> simpa [OnlyShort] using this
      rcases input with draw | (bytes | coordinate)
      · simp only [HiddenRows.stopped_private]
        rw [outside_stopped_private, map_bind]
        refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
        exact EvalDistEq.bind_right _ fun value => ih value (hnext value) known cache
      · have hlong : IsShort bytes := by
          rcases hshort.1 with hnot | hzero
          · simpa [LongSource] using hnot
          · omega
        simp only [HiddenRows.stopped_hash]
        rw [outside_stopped_hash]
        cases hp : model.parse bytes with
        | none =>
            simp only [rows_answer_none model table _ bytes hp]
            exact evalDist_ordinary_step model table bytes hlong next known cache
              fun answer cache' => ih answer (hnext answer) known cache'
        | some query =>
            dsimp only
            by_cases hstop : known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1)
            · simp only [hstop, and_self, ↓reduceIte, map_pure]
              exact OracleComp.EvalDistEq.bind_const _ _
            · by_cases hmatch : query.2 = table (model.incoming query.1)
              · have hknown : ¬known (model.incoming query.1) = none := fun h => hstop ⟨h, hmatch⟩
                simp only [hmatch, and_true, hknown, ↓reduceIte,
                  rows_answer_match model table _ bytes query hp hmatch]
                exact ih _ (hnext _) _ cache
              · simp only [hmatch, and_false, ↓reduceIte, rows_answer_miss model table _ bytes query hp hmatch]
                exact evalDist_ordinary_step model table bytes hlong next known cache
                  fun answer cache' => ih answer (hnext answer) known cache'
      · simp only [HiddenRows.stopped_reveal]
        rw [outside_stopped_reveal]
        exact ih _ (hnext _) _ cache

end Lazy

end FORS.Security.HiddenBridge
end

/-! ## Short queries -/
@[expose] public section

section

/-! The graph-view cost program of an internalized adversary queries only short ordinary
inputs, and so do its capped, traced and erased forms. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Short Internalize GraphView HiddenCost Concrete

attribute [local instance] Classical.propDecidable

def LongCost : CostSpec.Domain → Prop
  | .inl (.inr (.inl bytes)) => ¬IsShort bytes
  | _ => False

/-- Every ordinary query of a cost program is short. -/
def OnlyC {α : Type} (computation : OracleComp CostSpec α) : Prop :=
  computation.IsQueryBoundP LongCost 0

theorem OnlyC.pure' {α : Type} (value : α) : OnlyC (pure value : OracleComp CostSpec α) := trivial

theorem OnlyC.bind {α β : Type} {oa : OracleComp CostSpec α} {next : α → OracleComp CostSpec β}
    (h : OnlyC oa) (hnext : ∀ value, OnlyC (next value)) : OnlyC (oa >>= next) := by
  have := isQueryBoundP_bind (n := 0) (m := 0) h (fun value _ => hnext value)
  simpa [OnlyC] using this

theorem OnlyC.map {α β : Type} {oa : OracleComp CostSpec α} (f : α → β) (h : OnlyC oa) :
    OnlyC (f <$> oa) := by
  rw [OnlyC, isQueryBoundP_map_iff]
  exact h

theorem OnlyC.query {input : CostSpec.Domain} (h : ¬LongCost input) :
    OnlyC (liftM (CostSpec.query input) : OracleComp CostSpec _) := by
  rw [OnlyC, isQueryBoundP_query_iff]
  intro hlong
  exact absurd hlong h

theorem OnlyC.liftHash {α : Type} {oa : OracleComp HashSpec α} (h : Short.Only oa) :
    OnlyC (liftM oa : OracleComp CostSpec α) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      rw [Short.Only, isQueryBoundP_query_bind_iff] at h
      rw [liftM_bind]
      refine OnlyC.bind ?_ (fun answer => ih answer ?_)
      · change OnlyC (liftM (CostSpec.query (.inl (.inr (.inl input)))) : OracleComp CostSpec _)
        apply OnlyC.query
        intro hlong
        rcases h.1 with hshort | hzero
        · exact hshort hlong
        · omega
      · have hnext := h.2 answer
        split at hnext <;> simpa [Short.Only] using hnext

theorem OnlyC.liftProb {α : Type} (oa : ProbComp α) : OnlyC (liftM oa : OracleComp CostSpec α) := by
  induction oa using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      rw [liftM_bind]
      refine OnlyC.bind ?_ ih
      change OnlyC (liftM (CostSpec.query (.inl (.inl input))) : OracleComp CostSpec _)
      exact OnlyC.query (fun h => h)

theorem OnlyC.tick (amount : Nat) :
    OnlyC (HiddenCost.tick (H := Empty) (D := HashInput) (R := HashOutput) (ι := HiddenGraph.Coordinate) amount) :=
  OnlyC.query (fun h => h)

theorem OnlyC.reveal (coordinate : HiddenGraph.Coordinate) :
    OnlyC (HiddenCost.reveal (H := Empty) (D := HashInput) (R := HashOutput) coordinate) :=
  OnlyC.query (fun h => h)

theorem OnlyC.sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp CostSpec α)
    (h : ∀ index, OnlyC (computation index)) : OnlyC (Concrete.sequenceFin computation) := by
  induction n with
  | zero => exact OnlyC.pure' _
  | succ n ih =>
      rw [Concrete.sequenceFin]
      exact OnlyC.bind (h 0) (fun _ => OnlyC.bind (ih _ fun index => h index.succ) (fun _ => OnlyC.pure' _))

theorem OnlyC.writerLift {α : Type} {oa : OracleComp CostSpec α} (h : OnlyC oa) :
    OnlyC (liftM oa : WriterT (QueryLog SigningSpec) (OracleComp CostSpec) α).run := by
  rw [WriterT.run_liftM]
  exact OnlyC.map _ h

theorem Only.search (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (hmsg : Short.ShortMessage message) : ∀ attempts start,
    Short.Only (ReferenceChoice.search parameter lay tree leaf message attempts start)
  | 0, _ => Short.Only.pure' _
  | attempts + 1, start => by
      rw [ReferenceChoice.search]
      refine Short.Only.bind (Short.Only.encode _ _ _ _ _ hmsg _) (fun found => ?_)
      cases found with
      | none => exact Only.search parameter lay tree leaf message hmsg attempts (start + 1)
      | some _ => exact Short.Only.pure' _

theorem onlyC_query_bind {α : Type} {input : CostSpec.Domain} {next : CostSpec.Range input → OracleComp CostSpec α}
    (h : OnlyC (liftM (CostSpec.query input) >>= next)) :
    ¬LongCost input ∧ ∀ value, OnlyC (next value) := by
  rw [OnlyC, isQueryBoundP_query_bind_iff] at h
  refine ⟨fun hlong => ?_, fun value => ?_⟩
  · rcases h.1 with hnot | hzero
    · exact hnot hlong
    · omega
  · have := h.2 value
    split at this <;> simpa [OnlyC] using this

theorem OnlyC.cap {α : Type} {computation : OracleComp CostSpec α} (h : OnlyC computation) (budget : Nat) :
    OnlyC (HiddenCost.cap computation budget) := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      rw [Stop.cap_query_bind']
      split
      · exact OnlyC.bind (OnlyC.query hinput) (fun value => ih value (hnext value) _)
      · exact OnlyC.pure' _

theorem OnlyC.trace {α : Type} {computation : OracleComp CostSpec α} (h : OnlyC computation) :
    OnlyC (HiddenCost.trace computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      rw [HiddenCost.trace_query_bind]
      exact OnlyC.bind (OnlyC.query hinput) (fun value => OnlyC.map _ (ih value (hnext value)))

theorem OnlyC.erase {α : Type} {computation : OracleComp CostSpec α} (h : OnlyC computation) :
    OnlyShort (HiddenCost.erase computation) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simp [OnlyShort, HiddenCost.erase]
  | query_bind input next ih =>
      obtain ⟨hinput, hnext⟩ := onlyC_query_bind h
      have hbind : OnlyShort (HiddenCost.eraseQuery input >>= fun value => HiddenCost.erase (next value)) := by
        have hfirst : OnlyShort (HiddenCost.eraseQuery (D := HashInput) (R := HashOutput)
            (ι := HiddenGraph.Coordinate) input) := by
          rcases input with source | (amount | honest)
          · change OnlyShort (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
              source) : OracleComp _ _)
            rw [OnlyShort, isQueryBoundP_query_iff]
            intro hlong
            rcases source with draw | (bytes | coordinate)
            · exact hlong.elim
            · exact (hinput hlong).elim
            · exact hlong.elim
          · exact (trivial : (pure () : OracleComp (HiddenRows.SourceSpec HashInput HashOutput
              HiddenGraph.Coordinate) Unit).IsQueryBoundP LongSource 0)
          · exact Empty.elim honest
        have := isQueryBoundP_bind (n := 0) (m := 0) hfirst (fun value _ => ih value (hnext value))
        simpa [OnlyShort] using this
      simpa only [HiddenCost.erase, simulateQ_bind, simulateQ_spec_query] using hbind

attribute [local irreducible] ReferenceChoice.search encodingAttemptLimit digestAttemptLimit
  Concrete.messageDigest Concrete.messageDigestCall

theorem OnlyC.treeCostSource (data : PublicData) (index : Index) (κ : FTree) (leaf : FLeaf) :
    OnlyC (GraphView.treeCostSource data index κ leaf) := by
  unfold GraphView.treeCostSource
  exact OnlyC.bind (OnlyC.sequenceFin _ fun _ => OnlyC.reveal _) (fun _ => OnlyC.pure' _)

theorem OnlyC.sequenceDep : ∀ {n : Nat} {α : Fin n → Type}
    {computation : (i : Fin n) → OracleComp CostSpec (Option (α i))}, (∀ i, OnlyC (computation i)) →
      OnlyC (Concrete.sequenceDep computation)
  | 0, _, _, _ => OnlyC.pure' _
  | _ + 1, α, computation, h => by
      unfold Concrete.sequenceDep
      refine OnlyC.bind (h (Fin.last _)) (fun head => ?_)
      rcases head with _ | head
      · exact OnlyC.pure' _
      · refine OnlyC.bind (OnlyC.sequenceDep (α := fun i => α i.castSucc) fun i => h i.castSucc) (fun tail => ?_)
        rcases tail with _ | tail <;> exact OnlyC.pure' _

theorem shortMessage_keyMessage (data : PublicData) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Short.ShortMessage (data.keyMessage lay tree leaf) := by
  unfold PublicData.keyMessage
  split
  · exact Short.shortMessage_root _
  · exact Short.shortMessage_root _

theorem OnlyC.layerCostSearch (parameter : PublicParameter) (data : PublicData) (index : Index)
    (lay : Layer) : OnlyC (GraphView.layerCostSearch parameter data index lay) := by
  unfold GraphView.layerCostSearch GraphView.layerSearch
  refine OnlyC.bind (OnlyC.liftHash (Only.search _ _ _ _ _ (shortMessage_keyMessage _ _ _ _) _ _))
    (fun found => ?_)
  rcases found with _ | pair
  · exact OnlyC.pure' _
  · exact OnlyC.bind (OnlyC.tick _) (fun _ => OnlyC.pure' _)

theorem OnlyC.finishCostSource (parameter : PublicParameter) (data : PublicData) (message : Message)
    (randomness : Randomness) : OnlyC (GraphView.finishCostSource parameter data message randomness) := by
  unfold GraphView.finishCostSource
  refine OnlyC.bind (OnlyC.liftHash (Short.Only.messageDigest _ _ _ _)) (fun digest => ?_)
  refine OnlyC.bind (OnlyC.tick _) (fun _ => ?_)
  refine OnlyC.bind (OnlyC.sequenceDep fun lay => OnlyC.layerCostSearch _ _ _ lay) (fun found => ?_)
  rcases found with _ | found
  · exact OnlyC.pure' _
  · refine OnlyC.bind (OnlyC.sequenceFin _ fun _ => OnlyC.sequenceFin _ fun _ => OnlyC.reveal _)
      (fun _ => ?_)
    exact OnlyC.bind (OnlyC.sequenceFin _ fun _ => OnlyC.treeCostSource _ _ _ _) (fun _ => OnlyC.pure' _)

theorem OnlyC.signCostSourceLoop (parameter : PublicParameter) (data : PublicData) (message : Message)
    (step : Randomness) :
    ∀ attempts randomness,
      OnlyC (GraphView.signCostSourceLoop parameter data message step attempts randomness)
  | 0, _ => OnlyC.pure' _
  | attempts + 1, randomness => by
      rw [GraphView.signCostSourceLoop]
      refine OnlyC.bind (OnlyC.liftHash (Short.Only.messageDigestCall _ _ _ _ _)) (fun first => ?_)
      split
      · exact OnlyC.finishCostSource _ _ _ _
      · exact OnlyC.signCostSourceLoop parameter data message step attempts (randomness + step)

theorem OnlyC.signCostSource (parameter : PublicParameter) (data : PublicData) (message : Message) :
    OnlyC (GraphView.signCostSource parameter data message) := by
  unfold GraphView.signCostSource
  exact OnlyC.bind (OnlyC.liftProb _) (fun _ => OnlyC.signCostSourceLoop parameter data message _ _ _)

theorem OnlyC.costInteraction (parameter : PublicParameter) (data : PublicData) {β : Type}
    (M : OracleComp AdvSpec β) (h : OnlyAdv M) :
    OnlyC (simulateQ (costInteraction parameter data) M).run := by
  induction M using OracleComp.inductionOn with
  | pure value => exact OnlyC.pure' _
  | query_bind input next ih =>
      rw [OnlyAdv, isQueryBoundP_query_bind_iff] at h
      have hnext : ∀ answer, OnlyAdv (next answer) := fun answer => by
        have := h.2 answer
        split at this <;> simpa [OnlyAdv] using this
      rw [simulateQ_bind, WriterT.run_bind]
      refine OnlyC.bind ?_ (fun result => OnlyC.map _ (ih result.1 (hnext result.1)))
      rw [simulateQ_spec_query]
      rcases input with (draw | bytes) | message
      · change OnlyC (liftM (liftM (CostSpec.query (.inl (.inl draw))) : OracleComp CostSpec _) :
          WriterT (QueryLog SigningSpec) (OracleComp CostSpec) _).run
        exact OnlyC.writerLift (OnlyC.query (fun h => h))
      · have hshort : IsShort bytes := by
          rcases h.1 with hnot | hzero
          · simpa [LongAdv] using hnot
          · omega
        change OnlyC (liftM (liftM (CostSpec.query (.inl (.inr (.inl bytes)))) : OracleComp CostSpec _) :
          WriterT (QueryLog SigningSpec) (OracleComp CostSpec) _).run
        exact OnlyC.writerLift (OnlyC.query (fun hlong => hlong hshort))
      · change OnlyC ((QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
          (fun message => GraphView.signCostSource parameter data message)) message).run
        rw [QueryImpl.run_withLogging_apply]
        exact OnlyC.bind (OnlyC.signCostSource _ _ _) (fun _ => OnlyC.pure' _)

end FORS.Security.HiddenBridge

end

section

/-! For a computation that queries only short inputs, the stopped hidden-row experiment over a
uniformly sampled outside table on the short inputs has the law of the stopped experiment with an
actual lazy outside random oracle started from the structural cache. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Eager Internalize

attribute [local instance] Classical.propDecidable

theorem evalDist_stoppedExperiment_lazy {A α : Type}
    (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (cache : QueryCache HashSpec)
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (hshort : OnlyShort computation) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) :
    (($ᵗ Eager.Table) >>= fun outside =>
        HiddenRows.stoppedExperiment model (extend cache outside) computation known) =ᵈ (Option.map Prod.fst <$> HiddenOutside.stoppedExperiment model computation known cache) := by
  unfold HiddenRows.stoppedExperiment HiddenOutside.stoppedExperiment
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  rw [map_bind]
  exact EvalDistEq.bind_right _ fun table => evalDist_stopped_lazy model table computation hshort known cache

theorem probEvent_bind_congr₂ {α β γ : Type} (p : ProbComp α) (k₁ : α → ProbComp β)
    (k₂ : α → ProbComp γ) (event₁ : β → Prop) (event₂ : γ → Prop)
    (h : ∀ a, Pr{let x ← k₁ a}[event₁ x] = Pr{let x ← k₂ a}[event₂ x]) :
    Pr{let x ← p >>= k₁}[event₁ x] = Pr{let x ← p >>= k₂}[event₂ x] := by
  simp only [OracleComp.prEvent_bind_eq_tsum, h]

end FORS.Security.HiddenBridge

end
end

/-! ## Rich program -/
@[expose] public section

/-! A richer graph-view program returning the forgery, the signing log, the verifier's
answer and every revealed coordinate. The original win event is a function of its result. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open HiddenCost GraphView Concrete

attribute [local instance] Classical.propDecidable

section Generic

variable {D R ι H : Type}

def revealed : (SourceCostSpec D R ι H).Domain → List ι
  | .inl (.inr (.inr coordinate)) => [coordinate]
  | _ => []

/-- Record the coordinates of every privileged reveal, in order. -/
def withReveals {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    OracleComp (SourceCostSpec D R ι H) (α × List ι) :=
  OracleComp.construct (fun value => pure (value, []))
    (fun input _ next => do
      let value ← liftM ((SourceCostSpec D R ι H).query input)
      let result ← next value
      return (result.1, revealed input ++ result.2)) computation

theorem withReveals_pure {α : Type} (value : α) :
    withReveals (pure value : OracleComp (SourceCostSpec D R ι H) α) = pure (value, []) := rfl

theorem withReveals_query_bind {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) :
    withReveals (liftM ((SourceCostSpec D R ι H).query input) >>= next) =
      liftM ((SourceCostSpec D R ι H).query input) >>= fun value =>
        (fun result => (result.1, revealed input ++ result.2)) <$> withReveals (next value) := by
  simp only [withReveals, OracleComp.construct_query_bind, map_eq_bind_pure_comp]
  rfl

theorem fst_withReveals {α : Type} (computation : OracleComp (SourceCostSpec D R ι H) α) :
    Prod.fst <$> withReveals computation = computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [withReveals_query_bind, map_bind]
      congr 1
      funext value
      rw [Functor.map_map]
      exact ih value

theorem cap_query_bind_gen {α : Type} (input : (SourceCostSpec D R ι H).Domain)
    (next : (SourceCostSpec D R ι H).Range input → OracleComp (SourceCostSpec D R ι H) α) (budget : Nat) :
    cap (liftM ((SourceCostSpec D R ι H).query input) >>= next) budget =
      if sourceCost input ≤ budget then
        liftM ((SourceCostSpec D R ι H).query input) >>= fun value => cap (next value) (budget - sourceCost input)
      else pure none := rfl

theorem cap_map {α β : Type} (g : α → β) (computation : OracleComp (SourceCostSpec D R ι H) α)
    (budget : Nat) : cap (g <$> computation) budget = Option.map g <$> cap computation budget := by
  induction computation using OracleComp.inductionOn generalizing budget with
  | pure value => rfl
  | query_bind input next ih =>
      rw [map_bind, cap_query_bind_gen, cap_query_bind_gen]
      split
      · rw [map_bind]
        congr 1
        funext value
        exact ih value _
      · rfl

theorem trace_map {α β : Type} (g : α → β) (computation : OracleComp (SourceCostSpec D R ι H) α) :
    trace (g <$> computation) = (fun result => (g result.1, result.2)) <$> trace computation := by
  induction computation using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind input next ih =>
      rw [map_bind, trace_query_bind, trace_query_bind, map_bind]
      congr 1
      funext value
      rw [ih value, Functor.map_map, Functor.map_map]

theorem erase_map [HonestInputs H D] {α β : Type} (g : α → β) (computation : OracleComp (SourceCostSpec D R ι H) α) :
    erase (g <$> computation) = g <$> erase computation := by
  simp only [erase, simulateQ_map]

end Generic

theorem outside_stopped_map {A α β : Type}
    (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate) (table : HiddenGraph.Table)
    (g : α → β)
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec) :
    HiddenOutside.stopped model table (g <$> computation) known cache =
      Option.map (fun result => (g result.1, result.2)) <$>
        HiddenOutside.stopped model table computation known cache := by
  induction computation using OracleComp.inductionOn generalizing known cache with
  | pure value => rw [map_pure, HiddenOutside.stopped_pure, HiddenOutside.stopped_pure, map_pure]; rfl
  | query_bind input next ih =>
      rw [map_bind]
      rcases input with draw | (bytes | coordinate)
      · rw [outside_stopped_private, outside_stopped_private, map_bind]
        congr 1
        funext value
        exact ih value known cache
      · rw [outside_stopped_hash, outside_stopped_hash]
        cases model.parse bytes with
        | none =>
            simp only [map_bind]
            congr 1
            funext result
            exact ih _ known _
        | some query =>
            dsimp only
            split_ifs
            · simp
            · exact ih _ _ cache
            · simp only [map_bind]
              congr 1
              funext result
              exact ih _ known _
      · rw [outside_stopped_reveal, outside_stopped_reveal]
        exact ih _ _ cache

/-- Forgery, signing log and verifier answer of the graph-view game. -/
abbrev Outcome := Forgery × QueryLog SigningSpec × Bool

def outcomeWins (outcome : Outcome) : Bool :=
  decide (SigningTranscript.Valid outcome.2.1 ∧ ¬SigningTranscript.Contains outcome.2.1 outcome.1) &&
    outcome.2.2

noncomputable def costRestX (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    OracleComp CostSpec Outcome := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (forgery, log) ← (simulateQ (costInteraction parameter data) (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return (forgery, log, verified)

noncomputable def costGameX (parameter : PublicParameter) (data : PublicData) (adversary : Adversary) :
    OracleComp CostSpec Outcome := do
  HiddenCost.tick Prefix.keygenHashCost
  costRestX parameter data adversary

/-- The rich program run in the stopped and comparison worlds. -/
noncomputable def richProgram (adversary : Adversary) (q : Nat) (parameter : PublicParameter)
    (data : PublicData) : OracleComp CostSpec (Option Outcome × List HiddenGraph.Coordinate) :=
  withReveals (cap (costGameX parameter data adversary) q)

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- A stopped rich result that wins the original game. -/
def RichWin (result : ((Option Outcome × List HiddenGraph.Coordinate) × List (Entry HashInput)) ×
    QueryCache HashSpec) : Prop :=
  ∃ value, result.1.1.1 = some value ∧ outcomeWins value = true

/-- The data of one public/structural sample, with the walk steps `steps` (the steps matter only
to the signer; the keys and paths do not depend on them). -/
noncomputable def sampleData (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) (steps : Message → Randomness := fun _ => 0) :
    PublicData :=
  GraphView.publicData (labelsOf (splitMaterial parameterOutput highs remaining fixed)
    (splitAnswers highs remaining fixed)) steps

end FORS.Security.HiddenBridge
end

/-! ## Run support -/
@[expose] public section

/-! Every non-stopped lazy run is a run of one fixed answer function read off its final
cache, and each canonical row query in it had a reachable incoming coordinate: initially
known, revealed, or a successor of such a coordinate. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open HiddenCost GraphView Stop

attribute [local instance] Classical.propDecidable
noncomputable local instance supportCoordinateDecEq : DecidableEq HiddenGraph.Coordinate :=
  Classical.decEq _
noncomputable local instance supportInputDecEq : DecidableEq HashInput := Classical.decEq _

section Support

variable {A : Type} (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
  (table : HiddenGraph.Table)

/-- Coordinates reachable from knowledge and a list of reveals by row successors. -/
inductive Reach (known : HiddenReveal.Knowledge HiddenGraph.Coordinate)
    (reveals : List HiddenGraph.Coordinate) : HiddenGraph.Coordinate → Prop
  | known (coordinate : HiddenGraph.Coordinate) (value : Digest) :
      known coordinate = some value → Reach known reveals coordinate
  | reveal (coordinate : HiddenGraph.Coordinate) : coordinate ∈ reveals → Reach known reveals coordinate
  | succ (address : A) :
      Reach known reveals (model.incoming address) → Reach known reveals (model.outgoing address)

/-- Every canonical row input of the trace had a reachable incoming coordinate. -/
def NoHiddenGuess (known : HiddenReveal.Knowledge HiddenGraph.Coordinate)
    (reveals : List HiddenGraph.Coordinate) (entries : List (Entry HashInput)) : Prop :=
  ∀ bytes, Sum.inl bytes ∈ entries → ∀ query, model.parse bytes = some query →
    query.2 = table (model.incoming query.1) → Reach model known reveals (model.incoming query.1)

/-- The answer function determined by a final outside cache. -/
noncomputable def finalFn (cache : QueryCache HashSpec) : HashInput → HashOutput :=
  HiddenRows.answer model table (fun bytes => (cache bytes).getD 0)

theorem reach_mono {known known' : HiddenReveal.Knowledge HiddenGraph.Coordinate}
    {reveals reveals' : List HiddenGraph.Coordinate}
    (hknown : ∀ coordinate value, known coordinate = some value →
      Reach model known' reveals' coordinate)
    (hreveals : ∀ coordinate ∈ reveals, Reach model known' reveals' coordinate)
    {coordinate : HiddenGraph.Coordinate} (h : Reach model known reveals coordinate) :
    Reach model known' reveals' coordinate := by
  induction h with
  | known coordinate value hvalue => exact hknown coordinate value hvalue
  | reveal coordinate hmem => exact hreveals coordinate hmem
  | succ address _ ih => exact .succ address ih

theorem costRun_map {α β : Type} (f : HashInput → HashOutput) (g : α → β)
    (computation : OracleComp CostSpec α) :
    costRun f table (g <$> computation) =
      (fun result => (g result.1, result.2)) <$> costRun f table computation := by
  rw [costRun, trace_map, simulateQ_map, costRun]

theorem withReveals_query_bind' {α : Type} (input : CostSpec.Domain)
    (next : CostSpec.Range input → OracleComp CostSpec α) :
    withReveals (liftM (CostSpec.query input) >>= next) =
      liftM (CostSpec.query input) >>= fun value =>
        (fun result => (result.1, revealed input ++ result.2)) <$> withReveals (next value) :=
  withReveals_query_bind input next

theorem outsideRead_support (bytes : HashInput) (cache : QueryCache HashSpec)
    (result : HashOutput × QueryCache HashSpec)
    (hresult : result ∈ support (HiddenOutside.outsideRead bytes cache)) :
    result.2 bytes = some result.1 ∧ ∀ input answer, cache input = some answer → result.2 input = some answer := by
  unfold HiddenOutside.outsideRead at hresult
  cases hc : cache bytes with
  | some answer =>
      rw [QueryImpl.withCaching_run_some _ hc, support_pure, Set.mem_singleton_iff] at hresult
      subst result
      exact ⟨hc, fun _ _ h => h⟩
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc, support_map] at hresult
      obtain ⟨answer, _, rfl⟩ := hresult
      refine ⟨by change (cache.cacheQuery bytes answer) bytes = some answer
                 exact QueryCache.cacheQuery_self _ _ _, fun input value hinput => ?_⟩
      have hne : input ≠ bytes := by
        rintro rfl
        rw [hc] at hinput
        cases hinput
      change (cache.cacheQuery bytes answer) input = some value
      rw [QueryCache.cacheQuery_of_ne _ _ hne]
      exact hinput

theorem erase_trace_withReveals_query_bind {α : Type} (input : CostSpec.Domain)
    (next : CostSpec.Range input → OracleComp CostSpec α) :
    erase (trace (withReveals (liftM (CostSpec.query input) >>= next))) =
      eraseQuery input >>= fun value =>
        (fun result => ((result.1.1, revealed input ++ result.1.2), recorded input ++ result.2)) <$>
          erase (trace (withReveals (next value))) := by
  rw [withReveals_query_bind', erase_trace_query_bind]
  congr 1
  funext value
  rw [trace_map, erase_map, Functor.map_map]

omit model table in
theorem mem_support_option_map {α β : Type} (g : α → β) (program : ProbComp (Option α)) (value : β)
    (h : some value ∈ support (Option.map g <$> program)) :
    ∃ inner, some inner ∈ support program ∧ g inner = value := by
  rw [support_map] at h
  obtain ⟨result, hresult, heq⟩ := h
  cases result with
  | none => cases heq
  | some inner => exact ⟨inner, hresult, Option.some.inj heq⟩

/-- **Lazy stopped support.** -/
theorem lazy_support {β : Type} (computation : OracleComp CostSpec β) :
    ∀ (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec)
      (cacheF : HiddenOutside.Cache HashInput HashOutput)
      (value : β × List HiddenGraph.Coordinate) (entries : List (Entry HashInput)),
      some ((value, entries), cacheF) ∈ support
        (HiddenOutside.stopped model table (erase (trace (withReveals computation))) known cache) →
      (∀ input answer, cache input = some answer → cacheF input = some answer) ∧
      (value, entries) ∈ support (costRun (finalFn model table cacheF) table (withReveals computation)) ∧
      NoHiddenGuess model table known value.2 entries := by
  induction computation using OracleComp.inductionOn with
  | pure result =>
      intro known cache cacheF value entries h
      rw [show erase (trace (withReveals (pure result : OracleComp CostSpec β))) = pure ((result, []), [])
        from rfl, HiddenOutside.stopped_pure] at h
      rw [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨fun _ _ hc => hc, ?_, fun _ hmem => by simp at hmem⟩
      change ((result, []), []) ∈ support (costRun _ table (pure (result, [])))
      rw [costRun_pure]
      simp
  | query_bind input next ih =>
      intro known cache cacheF value entries h
      rw [erase_trace_withReveals_query_bind] at h
      rw [withReveals_query_bind', costRun_query_bind]
      rcases input with (draw | (bytes | coordinate)) | (amount | honest)
      · -- private draw
        change some _ ∈ support (HiddenOutside.stopped model table
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query (.inl draw)) >>= _)
          known cache) at h
        rw [outside_stopped_private, mem_support_bind_iff] at h
        obtain ⟨sample, hsample, h⟩ := h
        rw [outside_stopped_map] at h
        obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        obtain ⟨hcache, hrun, hguess⟩ := ih sample known cache _ value' entries' hinner
        refine ⟨hcache, ?_, ?_⟩
        · rw [mem_support_bind_iff]
          refine ⟨sample, hsample, ?_⟩
          rw [costRun_map, Functor.map_map, support_map]
          exact ⟨(value', entries'), hrun, rfl⟩
        · intro bytes hmem query hparse hmatch
          simp only [recorded, List.nil_append] at hmem
          exact hguess bytes hmem query hparse hmatch
      · -- ordinary query
        change some _ ∈ support (HiddenOutside.stopped model table
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
            (.inr (.inl bytes))) >>= _) known cache) at h
        rw [outside_stopped_hash] at h
        simp only [revealed, recorded, List.nil_append, List.singleton_append] at h ⊢
        have hfirst : fixedCostP (finalFn model table cacheF) table (.inl (.inr (.inl bytes))) =
            pure (finalFn model table cacheF bytes) := rfl
        rw [hfirst, pure_bind]
        cases hp : model.parse bytes with
        | none =>
            simp only [hp] at h
            rw [mem_support_bind_iff] at h
            obtain ⟨read, hread, h⟩ := h
            rw [outside_stopped_map] at h
            obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
            simp only [Prod.mk.injEq] at heq
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
            obtain ⟨hcache, hrun, hguess⟩ := ih read.1 known read.2 _ value' entries' hinner
            obtain ⟨hbytes, hgrow⟩ := outsideRead_support bytes cache read hread
            have hanswer : finalFn model table cacheF' bytes = read.1 := by
              rw [finalFn, rows_answer_none model table _ bytes hp, hcache _ _ hbytes]
              rfl
            refine ⟨fun input answer hc => hcache _ _ (hgrow _ _ hc), ?_, ?_⟩
            · rw [hanswer, support_map]
              exact ⟨(value', entries'), by simpa using hrun, rfl⟩
            · intro other hmem query hparse hmatch
              rcases List.mem_cons.mp hmem with heq | hmem
              · cases heq
                rw [hp] at hparse
                cases hparse
              · exact hguess other hmem query hparse hmatch
        | some query =>
            simp only [hp] at h
            by_cases hstop : known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1)
            · rw [ite_eq_left hstop] at h
              simp at h
            · rw [ite_eq_right hstop] at h
              by_cases hmatch : query.2 = table (model.incoming query.1)
              · rw [ite_eq_left hmatch, outside_stopped_map] at h
                have hknown : known (model.incoming query.1) ≠ none := fun hnone => hstop ⟨hnone, hmatch⟩
                obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
                simp only [Prod.mk.injEq] at heq
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
                obtain ⟨hcache, hrun, hguess⟩ := ih _ _ cache _ value' entries' hinner
                have hanswer : finalFn model table cacheF' bytes =
                    model.combine query.1 (table (model.outgoing query.1)) := by
                  rw [finalFn, rows_answer_match model table _ bytes query hp hmatch]
                refine ⟨hcache, ?_, ?_⟩
                · rw [hanswer, support_map]
                  exact ⟨(value', entries'), by simpa using hrun, rfl⟩
                · obtain ⟨incomingValue, hincoming⟩ := Option.ne_none_iff_exists'.mp hknown
                  intro other hmem query' hparse hmatch'
                  rcases List.mem_cons.mp hmem with heq | hmem
                  · cases heq
                    rw [hp] at hparse
                    cases hparse
                    exact .known _ _ hincoming
                  · refine reach_mono model ?_ (fun c hc => .reveal _ hc)
                      (hguess other hmem query' hparse hmatch')
                    intro c v hc
                    by_cases heq : c = model.outgoing query.1
                    · subst c
                      exact .succ query.1 (.known _ _ hincoming)
                    · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hc
                      exact .known _ _ hc
              · rw [ite_eq_right hmatch, mem_support_bind_iff] at h
                obtain ⟨read, hread, h⟩ := h
                rw [outside_stopped_map] at h
                obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
                simp only [Prod.mk.injEq] at heq
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
                obtain ⟨hcache, hrun, hguess⟩ := ih read.1 known read.2 _ value' entries' hinner
                obtain ⟨hbytes, hgrow⟩ := outsideRead_support bytes cache read hread
                have hanswer : finalFn model table cacheF' bytes = read.1 := by
                  rw [finalFn, rows_answer_miss model table _ bytes query hp hmatch, hcache _ _ hbytes]
                  rfl
                refine ⟨fun input answer hc => hcache _ _ (hgrow _ _ hc), ?_, ?_⟩
                · rw [hanswer, support_map]
                  exact ⟨(value', entries'), by simpa using hrun, rfl⟩
                · intro other hmem query' hparse hmatch'
                  rcases List.mem_cons.mp hmem with heq | hmem
                  · cases heq
                    rw [hp] at hparse
                    cases hparse
                    exact absurd hmatch' hmatch
                  · exact hguess other hmem query' hparse hmatch'
      · -- reveal
        change some _ ∈ support (HiddenOutside.stopped model table
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
            (.inr (.inr coordinate))) >>= _) known cache) at h
        rw [outside_stopped_reveal, outside_stopped_map] at h
        obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        obtain ⟨hcache, hrun, hguess⟩ := ih _ _ cache _ value' entries' hinner
        refine ⟨hcache, ?_, ?_⟩
        · rw [mem_support_bind_iff]
          refine ⟨table coordinate, by simp [fixedCostP], ?_⟩
          rw [costRun_map, Functor.map_map, support_map]
          exact ⟨(value', entries'), hrun, rfl⟩
        · intro bytes hmem query hparse hmatch
          simp only [recorded, List.nil_append] at hmem
          refine reach_mono model ?_ ?_ (hguess bytes hmem query hparse hmatch)
          · intro other value hother
            by_cases heq : other = coordinate
            · subst other
              exact .reveal _ (by simp [revealed])
            · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hother
              exact .known _ _ hother
          · intro other hmem'
            exact .reveal _ (by simp [revealed, hmem'])
      · -- virtual tick
        change some _ ∈ support (HiddenOutside.stopped model table (pure () >>= _) known cache) at h
        rw [pure_bind, outside_stopped_map] at h
        obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        obtain ⟨hcache, hrun, hguess⟩ := ih () known cache _ value' entries' hinner
        refine ⟨hcache, ?_, ?_⟩
        · rw [mem_support_bind_iff]
          refine ⟨(), by simp [fixedCostP], ?_⟩
          rw [costRun_map, Functor.map_map, support_map]
          exact ⟨(value', entries'), hrun, rfl⟩
        · intro bytes hmem query hparse hmatch
          simp only [recorded, List.singleton_append, List.mem_cons, reduceCtorEq, false_or] at hmem
          exact hguess bytes hmem query hparse hmatch
      · exact Empty.elim honest

/-- Queried inputs other than canonical row inputs are in the final outside cache. -/
def CachedQueries (cacheF : QueryCache HashSpec) (entries : List (Entry HashInput)) : Prop :=
  ∀ bytes, Sum.inl bytes ∈ entries →
    (∀ query, model.parse bytes = some query → ¬query.2 = table (model.incoming query.1)) →
      cacheF bytes ≠ none

theorem lazy_cached {β : Type} (computation : OracleComp CostSpec β) :
    ∀ (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) (cache : QueryCache HashSpec)
      (cacheF : HiddenOutside.Cache HashInput HashOutput)
      (value : β × List HiddenGraph.Coordinate) (entries : List (Entry HashInput)),
      some ((value, entries), cacheF) ∈ support
        (HiddenOutside.stopped model table (erase (trace (withReveals computation))) known cache) →
      (∀ input answer, cache input = some answer → cacheF input = some answer) ∧
      CachedQueries model table cacheF entries := by
  induction computation using OracleComp.inductionOn with
  | pure result =>
      intro known cache cacheF value entries h
      rw [show erase (trace (withReveals (pure result : OracleComp CostSpec β))) = pure ((result, []), [])
        from rfl, HiddenOutside.stopped_pure] at h
      rw [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨fun _ _ hc => hc, fun _ hmem => by simp at hmem⟩
  | query_bind input next ih =>
      intro known cache cacheF value entries h
      rw [erase_trace_withReveals_query_bind] at h
      rcases input with (draw | (bytes | coordinate)) | (amount | honest)
      · change some _ ∈ support (HiddenOutside.stopped model table
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query (.inl draw)) >>= _)
          known cache) at h
        rw [outside_stopped_private, mem_support_bind_iff] at h
        obtain ⟨sample, -, h⟩ := h
        rw [outside_stopped_map] at h
        obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        obtain ⟨hcache, hcached⟩ := ih sample known cache _ value' entries' hinner
        refine ⟨hcache, fun bytes hmem => ?_⟩
        simp only [recorded, List.nil_append] at hmem
        exact hcached bytes hmem
      · change some _ ∈ support (HiddenOutside.stopped model table
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
            (.inr (.inl bytes))) >>= _) known cache) at h
        rw [outside_stopped_hash] at h
        simp only [revealed, recorded, List.nil_append, List.singleton_append] at h ⊢
        -- shared outside-read branch
        have hreadCase : some ((value, entries), cacheF) ∈ support
            (HiddenOutside.outsideRead bytes cache >>= fun result =>
              HiddenOutside.stopped model table
                ((fun result => ((result.1.1, result.1.2), Sum.inl bytes :: result.2)) <$>
                  erase (trace (withReveals (next result.1)))) known result.2) →
            (∀ input answer, cache input = some answer → cacheF input = some answer) ∧
            CachedQueries model table cacheF entries := by
          intro h
          rw [mem_support_bind_iff] at h
          obtain ⟨read, hread, h⟩ := h
          rw [outside_stopped_map] at h
          obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
          obtain ⟨hcache, hcached⟩ := ih read.1 known read.2 _ value' entries' hinner
          obtain ⟨hbytes, hgrow⟩ := outsideRead_support bytes cache read hread
          refine ⟨fun input answer hc => hcache _ _ (hgrow _ _ hc), fun other hmem hnot => ?_⟩
          rcases List.mem_cons.mp hmem with heq | hmem
          · cases heq
            rw [hcache _ _ hbytes]
            exact Option.some_ne_none _
          · exact hcached other hmem hnot
        cases hp : model.parse bytes with
        | none =>
            simp only [hp] at h
            exact hreadCase h
        | some query =>
            simp only [hp] at h
            by_cases hstop : known (model.incoming query.1) = none ∧ query.2 = table (model.incoming query.1)
            · rw [ite_eq_left hstop] at h
              simp at h
            · rw [ite_eq_right hstop] at h
              by_cases hmatch : query.2 = table (model.incoming query.1)
              · rw [ite_eq_left hmatch, outside_stopped_map] at h
                obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
                simp only [Prod.mk.injEq] at heq
                obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
                obtain ⟨hcache, hcached⟩ := ih _ _ cache _ value' entries' hinner
                refine ⟨hcache, fun other hmem hnot => ?_⟩
                rcases List.mem_cons.mp hmem with heq | hmem
                · cases heq
                  exact absurd hmatch (hnot query hp)
                · exact hcached other hmem hnot
              · rw [ite_eq_right hmatch] at h
                exact hreadCase h
      · change some _ ∈ support (HiddenOutside.stopped model table
          (liftM ((HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate).query
            (.inr (.inr coordinate))) >>= _) known cache) at h
        rw [outside_stopped_reveal, outside_stopped_map] at h
        obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        obtain ⟨hcache, hcached⟩ := ih _ _ cache _ value' entries' hinner
        refine ⟨hcache, fun bytes hmem => ?_⟩
        simp only [recorded, List.nil_append] at hmem
        exact hcached bytes hmem
      · change some _ ∈ support (HiddenOutside.stopped model table (pure () >>= _) known cache) at h
        rw [pure_bind, outside_stopped_map] at h
        obtain ⟨⟨⟨value', entries'⟩, cacheF'⟩, hinner, heq⟩ := mem_support_option_map _ _ _ h
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
        obtain ⟨hcache, hcached⟩ := ih () known cache _ value' entries' hinner
        refine ⟨hcache, fun bytes hmem => ?_⟩
        simp only [recorded, List.singleton_append, List.mem_cons, reduceCtorEq, false_or] at hmem
        exact hcached bytes hmem
      · exact Empty.elim honest

/-- `lazy_support` for the rich program, its run stated of `richProgram` as the stopped run is. -/
theorem lazy_support_rich (adversary : Adversary) (q : Nat) (parameter : PublicParameter)
    (data : PublicData) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate)
    (cache : QueryCache HashSpec)
    (cacheF : HiddenOutside.Cache HashInput HashOutput) (value : Option Outcome × List HiddenGraph.Coordinate)
    (entries : List (Entry HashInput))
    (h : some ((value, entries), cacheF) ∈ support (HiddenOutside.stopped model table
      (erase (trace (richProgram adversary q parameter data))) known cache)) :
    (∀ input answer, cache input = some answer → cacheF input = some answer) ∧
      (value, entries) ∈ support (costRun (finalFn model table cacheF) table
        (richProgram adversary q parameter data)) ∧
      NoHiddenGuess model table known value.2 entries := by
  unfold richProgram at h ⊢
  exact lazy_support model table _ known cache cacheF value entries h

/-- `lazy_cached` for the rich program. -/
theorem lazy_cached_rich (adversary : Adversary) (q : Nat) (parameter : PublicParameter)
    (data : PublicData) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate)
    (cache : QueryCache HashSpec)
    (cacheF : HiddenOutside.Cache HashInput HashOutput) (value : Option Outcome × List HiddenGraph.Coordinate)
    (entries : List (Entry HashInput))
    (h : some ((value, entries), cacheF) ∈ support (HiddenOutside.stopped model table
      (erase (trace (richProgram adversary q parameter data))) known cache)) :
    (∀ input answer, cache input = some answer → cacheF input = some answer) ∧
      CachedQueries model table cacheF entries := by
  unfold richProgram at h
  exact lazy_cached model table _ known cache cacheF value entries h

end Support

end FORS.Security.HiddenBridge
end

/-! ## Prepared encodings -/
@[expose] public section

/-! Every canonical WOTS encoding-search input of the candidate key is answered from an
independent pre-sampled table placed in the lazy outside oracle's initial cache. Encoding
targets are then fixed before the run. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.HiddenBridge

variable [Params]

open Eager Short HiddenCost Concrete

attribute [local instance] Classical.propDecidable

/-- Every key's canonical WOTS encoding search of its message, run in order. -/
def searchAll (parameter : PublicParameter) (message : OtsKey → HashInput) :
    OracleComp HashSpec (OtsKey → Option (Counter × Encoding)) := do
  let found ← Concrete.sequenceFin fun lay : Layer => Concrete.sequenceFin fun tree : TreeIndex =>
    Concrete.sequenceFin fun leaf : LeafIndex =>
      ReferenceChoice.search parameter lay tree leaf (message (lay, tree, leaf)) encodingAttemptLimit 0
  return fun key => found key.1 key.2.1 key.2.2

theorem Only.searchAll (parameter : PublicParameter) (message : OtsKey → HashInput)
    (hmsg : ∀ key, Short.ShortMessage (message key)) :
    Short.Only (searchAll parameter message) :=
  Short.Only.bind (Short.Only.sequenceFin _ fun _ => Short.Only.sequenceFin _ fun _ =>
    Short.Only.sequenceFin _ fun _ => Only.search _ _ _ _ _ (hmsg _) _ _) (fun _ => Short.Only.pure' _)

/-- The public message of every key. -/
def keyMessages (data : GraphView.PublicData) : OtsKey → HashInput := fun key =>
  data.keyMessage key.1 key.2.1 key.2.2

/-- Running any short hash computation on the lazy oracle first, then sampling the remaining
table, is the eager table itself. Only the resulting cache is kept. -/
theorem evalDist_eager_prefix {β γ : Type} (computation : OracleComp HashSpec γ)
    (hshort : Short.Only computation) (cache : QueryCache HashSpec)
    (next : (HashInput → HashOutput) → ProbComp β) :
    (($ᵗ Eager.Table) >>= fun outside => next (extend cache outside)) =ᵈ ((simulateQ randomOracle computation).run cache >>= fun result =>
        ($ᵗ Eager.Table) >>= fun outside => next (extend result.2 outside)) := by
  induction computation using OracleComp.inductionOn generalizing cache with
  | pure value =>
      simp only [simulateQ_pure, StateT.run_pure, pure_bind, EvalDistEq.refl]
  | query_bind input next' ih =>
      rw [Short.Only, isQueryBoundP_query_bind_iff] at hshort
      have hnext : ∀ answer, Short.Only (next' answer) := fun answer => by
        have := hshort.2 answer
        split at this <;> simpa [Short.Only] using this
      have hinput : IsShort input := by
        rcases hshort.1 with hnot | hzero
        · exact Classical.not_not.mp hnot
        · omega
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      change _ =ᵈ (randomOracle (spec := HashSpec) input).run cache >>= _
      cases hc : cache input with
      | some answer =>
          rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
          exact ih answer (hnext answer) cache
      | none =>
          rw [QueryImpl.withCaching_run_none _ hc, bind_map_left]
          have hupdate : ∀ (answer : HashOutput) (outside : Eager.Table),
              next (extend (cache.cacheQuery input answer) outside) =
                (fun table => next (extend cache table)) (Function.update outside ⟨input, hinput⟩ answer) := by
            intro answer outside
            simp only [extend_cacheQuery cache outside hinput hc answer]
          have hassoc : (($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer => ($ᵗ Eager.Table) >>=
                fun outside => pure (Function.update outside ⟨input, hinput⟩ answer)) >>=
                  (fun outside => next (extend cache outside)) =
              ($ᵗ HashOutput : ProbComp HashOutput) >>= fun answer => ($ᵗ Eager.Table) >>= fun outside =>
                next (extend (cache.cacheQuery input answer) outside) := by
            simp only [bind_assoc, pure_bind, hupdate]
          refine ((uniformSample_bind_update_evalDistEq (D := ShortIn) (R := HashOutput)
            ⟨input, hinput⟩).bind_left _).symm.trans ?_
          rw [hassoc]
          change _ =ᵈ uniformSampleImpl (spec := HashSpec) input >>= _
          exact EvalDistEq.bind_right _ fun answer => ih answer (hnext answer) _

theorem evalDist_stoppedExperiment_prep {A α : Type}
    (model : HiddenRows.Model HashInput HashOutput A HiddenGraph.Coordinate)
    (base : QueryCache HashSpec) (parameter : PublicParameter) (data : GraphView.PublicData)
    (computation : OracleComp (HiddenRows.SourceSpec HashInput HashOutput HiddenGraph.Coordinate) α)
    (hshort : OnlyShort computation) (known : HiddenReveal.Knowledge HiddenGraph.Coordinate) :
    (($ᵗ Eager.Table) >>= fun outside =>
        HiddenRows.stoppedExperiment model (extend base outside) computation known) =ᵈ ((simulateQ randomOracle (searchAll parameter (keyMessages data))).run base >>= fun prepared =>
        Option.map Prod.fst <$> HiddenOutside.stoppedExperiment model computation known prepared.2) := by
  refine (evalDist_eager_prefix (searchAll parameter (keyMessages data))
    (Only.searchAll parameter _ fun key => shortMessage_keyMessage data _ _ _) base
    (fun outside => HiddenRows.stoppedExperiment model outside computation known)).trans ?_
  exact EvalDistEq.bind_right _ fun prepared =>
    evalDist_stoppedExperiment_lazy model _ computation hshort known

section Game

open Completeness SeedModel Graph Assembly Reduce HiddenGraph Internalize GraphView

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- The preparation run of one sample: every canonical encoding search, started from the
structural cache. -/
noncomputable def preparation (parameterOutput : HashOutput) (fixed : HiddenGraph.Table)
    (highs : CoordinateHighs) (remaining : RemainingOutputs) :
    ProbComp ((OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec) :=
  (simulateQ randomOracle (searchAll (truncateHash parameterOutput)
    (keyMessages (sampleData parameterOutput fixed highs remaining)))).run
    (structCache (splitMaterial parameterOutput highs remaining fixed) (splitAnswers highs remaining fixed))

end Game

end FORS.Security.HiddenBridge
end
