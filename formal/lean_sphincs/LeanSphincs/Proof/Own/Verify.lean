module

public import LeanSphincs.Proof.Own.Bound
public import LeanSphincs.Proof.Classification.Verifier
public import LeanSphincs.Proof.Configurations
public import LeanSphincs.Proof.Transfer.CostCombinators

@[expose] public section

/-! The hash calls of one verification, on every path (`verify_hashBound`): the digest calls, per FORS tree the
leaf and `forsHeight` nodes, the hash of the roots, per layer the encoding, the chain steps and the leaf, and one
node per level of the hypertree. A rejected signature makes no more. It is 812 at the two keys. -/

open OracleComp OracleSpec
open leanSphincs.Transfer (isWeightBound_query)

namespace leanSphincs.Security

variable [Params]

open Concrete

set_option backward.isDefEq.respectTransparency false

/-- The hash calls of one verification. -/
def verifierHashCalls : ℕ :=
  digestCalls + forsTrees * (1 + forsHeight) + 1 + numLayers * (2 + Completeness.verifierChainSteps) + totalHeight

/-! ### The algebra of `HashBound` -/

theorem HashBound.bind {α β : Type} {oa : OracleComp HashSpec α} {ob : α → OracleComp HashSpec β} {a b c : ℕ}
    (ha : HashBound oa a) (hb : ∀ x, HashBound (ob x) b) (hc : a + b ≤ c) : HashBound (oa >>= ob) c :=
  (Common.QueryCostAtMost.bind ha hb).mono hc

/-- The continuation is bounded on the values the first part can return. -/
theorem HashBound.bind_of_support {α β : Type} {oa : OracleComp HashSpec α} {ob : α → OracleComp HashSpec β}
    {a b c : ℕ} (ha : HashBound oa a) (hb : ∀ x ∈ support oa, HashBound (ob x) b) (hc : a + b ≤ c) :
    HashBound (oa >>= ob) c :=
  (Common.QueryCostAtMost.bind_of_support ha hb).mono hc

theorem HashBound.oracleHash (input : HashInput) :
    HashBound (Concrete.oracleHash input : OracleComp HashSpec HashOutput) 1 := by
  simp only [Concrete.oracleHash, HasQuery.query]
  exact isWeightBound_query (fun _ => 1) input

theorem HashBound.tweakableHash (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    HashBound (Concrete.tweakableHash parameter domain payload : OracleComp HashSpec Digest) 1 := by
  unfold Concrete.tweakableHash
  exact (HashBound.oracleHash _).bind (fun _ => hashBound_pure _ 0) le_rfl

theorem HashBound.sequenceFin {α : Type} {n : ℕ} (computation : Fin n → OracleComp HashSpec α)
    (c : Fin n → ℕ) (h : ∀ i, HashBound (computation i) (c i)) :
    HashBound (Concrete.sequenceFin computation) (∑ i, c i) := by
  induction n with
  | zero => exact hashBound_pure _ _
  | succ n ih =>
      rw [Concrete.sequenceFin, Fin.sum_univ_succ]
      exact (h 0).bind (fun _ => (ih _ _ fun i => h i.succ).bind (fun _ => hashBound_pure _ 0)
        (Nat.add_zero _).le) le_rfl

theorem HashBound.sequenceFin_const {α : Type} {n : ℕ} (computation : Fin n → OracleComp HashSpec α) (c : ℕ)
    (h : ∀ i, HashBound (computation i) c) : HashBound (Concrete.sequenceFin computation) (n * c) := by
  have := HashBound.sequenceFin computation (fun _ => c) h
  simpa using this

/-! ### The parts of the verifier -/

theorem HashBound.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    HashBound (Concrete.messageDigest parameter root message randomness : OracleComp HashSpec MessageDigest)
      digestCalls := by
  unfold Concrete.messageDigest
  refine (HashBound.sequenceFin_const _ 1 fun call => ?_).bind (fun _ => hashBound_pure _ 0) (by omega)
  unfold Concrete.messageDigestCall
  exact HashBound.oracleHash _

theorem HashBound.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) : ∀ levels value,
      HashBound (Concrete.forsFold parameter index κ leaf path levels value : OracleComp HashSpec Digest) levels
  | 0, value => hashBound_pure _ _
  | levels + 1, value => by
      rw [Concrete.forsFold]
      refine (HashBound.forsFold parameter index κ leaf path levels value).bind (b := 1) (fun current => ?_) le_rfl
      dsimp only
      split
      · split
        · exact HashBound.tweakableHash _ _ _
        · exact HashBound.tweakableHash _ _ _
      · exact hashBound_pure _ _

/-- The FORS key of an opening: per tree the leaf and `forsHeight` nodes, then the hash of the roots. -/
theorem HashBound.forsRecover (parameter : PublicParameter) (index : Index) (leaves : FTree → FLeaf)
    (opening : FTree → TreeOpening) :
    HashBound (Concrete.forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey)
      (forsTrees * (1 + forsHeight) + 1) := by
  unfold Concrete.forsRecover Concrete.treeRecover Concrete.forsRootsHash Concrete.forsLeafHash
  exact (HashBound.sequenceFin_const _ _ fun _ => (HashBound.tweakableHash _ _ _).bind
    (fun _ => HashBound.forsFold _ _ _ _ _ _ _) le_rfl).bind
    (fun _ => HashBound.tweakableHash _ _ _) le_rfl

theorem HashBound.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (start : ℕ) : ∀ steps value,
      HashBound (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value : OracleComp HashSpec Digest)
        steps
  | 0, value => hashBound_pure _ _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine (HashBound.chainWalk parameter lay tree leaf chainIdx start steps value).bind (b := 1)
        (fun previous => ?_) le_rfl
      split
      · exact HashBound.tweakableHash _ _ _
      · exact hashBound_pure _ _

theorem HashBound.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) :
    HashBound (Concrete.encode parameter lay tree leaf message counter : OracleComp HashSpec (Option Encoding))
      1 := by
  unfold Concrete.encode
  exact (HashBound.oracleHash _).bind (fun _ => hashBound_pure _ 0) le_rfl

/-- An encoding that the verifier reads has the target sum, whatever the oracle answers. -/
theorem encode_support_valid (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (word : Encoding)
    (h : some word ∈ support (Concrete.encode parameter lay tree leaf message counter :
      OracleComp HashSpec (Option Encoding))) : TargetSum.Valid word := by
  unfold Concrete.encode at h
  rw [mem_support_bind_iff] at h
  obtain ⟨output, -, h⟩ := h
  rw [support_pure, Set.mem_singleton_iff] at h
  unfold TargetSum.decodeOutput at h
  split at h
  next hvalid =>
    cases Option.some.inj h
    exact hvalid
  next => cases h

/-- A one-time leaf: the encoding, the chain steps of an admissible encoding and the leaf; the encoding alone
when it is rejected. -/
theorem HashBound.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) (values : ChainIndex → Digest) :
    HashBound (Concrete.otsLeaf parameter lay tree leaf message counter values : OracleComp HashSpec (Option Digest))
      (2 + Completeness.verifierChainSteps) := by
  unfold Concrete.otsLeaf
  refine (HashBound.encode _ _ _ _ _ _).bind_of_support (b := Completeness.verifierChainSteps + 1)
    (fun encoding henc => ?_) (by omega)
  cases encoding with
  | none => exact hashBound_pure _ _
  | some encoding =>
      have hvalid := encode_support_valid _ _ _ _ _ _ encoding henc
      refine (HashBound.sequenceFin _ (fun chainIdx => chainLength - 1 - (encoding chainIdx).val)
        fun chainIdx => ?_).bind (b := 1) (fun _ => ?_)
        (le_of_eq (by rw [Completeness.verification_chain_steps encoding hvalid]))
      · unfold Concrete.recoverChain
        exact HashBound.chainWalk _ _ _ _ _ _ _ _
      · unfold Concrete.leafHash
        exact (HashBound.tweakableHash _ _ _).bind (fun _ => hashBound_pure _ 0) le_rfl

theorem HashBound.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (path : ℕ → Digest) : ∀ levels value,
      HashBound (Concrete.treeFold parameter lay tree leaf path levels value : OracleComp HashSpec Digest) levels
  | 0, value => hashBound_pure _ _
  | levels + 1, value => by
      rw [Concrete.treeFold]
      refine (HashBound.treeFold parameter lay tree leaf path levels value).bind (b := 1) (fun current => ?_) le_rfl
      dsimp only
      split
      · exact HashBound.tweakableHash _ _ _
      · exact HashBound.tweakableHash _ _ _

/-- The hash calls of the walk through the layers below `n`: per layer the one-time leaf and its path. -/
def layersHashCalls (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n,
    if h : j < numLayers then 2 + Completeness.verifierChainSteps + layerHeight ⟨j, h⟩ else 0

theorem layersHashCalls_succ (n : ℕ) (h : n < numLayers) :
    layersHashCalls (n + 1) = layersHashCalls n + (2 + Completeness.verifierChainSteps + layerHeight ⟨n, h⟩) := by
  unfold layersHashCalls
  rw [Finset.sum_range_succ, dite_eq_left h]

theorem layersHashCalls_all :
    layersHashCalls numLayers = numLayers * (2 + Completeness.verifierChainSteps) + totalHeight := by
  unfold layersHashCalls
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => if h : j < numLayers then 2 + Completeness.verifierChainSteps + layerHeight ⟨j, h⟩ else 0) numLayers]
  have hlay : ∀ lay : Layer, (if h : lay.val < numLayers then
      2 + Completeness.verifierChainSteps + layerHeight ⟨lay.val, h⟩ else 0) =
      2 + Completeness.verifierChainSteps + layerHeight lay := fun lay => dite_eq_left lay.isLt
  rw [Finset.sum_congr rfl fun lay _ => hlay lay, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, sum_layerHeight]

theorem HashBound.verifyLayers (parameter : PublicParameter) (index : Index) (signature : Signature) :
    ∀ (n : ℕ) (message : HashInput),
      HashBound (Concrete.verifyLayers parameter index signature n message : OracleComp HashSpec (Option Digest))
        (layersHashCalls n)
  | 0, _ => hashBound_pure _ _
  | n + 1, message => by
      rw [Concrete.verifyLayers]
      split
      · next hlayer =>
        refine (HashBound.otsLeaf _ _ _ _ _ _ _).bind (b := layerHeight ⟨n, hlayer⟩ + layersHashCalls n)
          (fun value => ?_) (by rw [layersHashCalls_succ n hlayer]; omega)
        cases value with
        | none => exact hashBound_pure _ _
        | some value =>
            refine (HashBound.treeFold _ _ _ _ _ _ value).bind (b := layersHashCalls n) (fun root => ?_) le_rfl
            split
            · exact hashBound_pure _ _
            · exact HashBound.verifyLayers parameter index signature n _
      · exact hashBound_pure _ _

/-- A verification makes at most `verifierHashCalls` hash calls on every path, rejected signatures included. -/
theorem verify_hashBound (pk : PublicKey) (message : Message) (signature : Signature) :
    HashBound (Concrete.verify pk message signature : OracleComp HashSpec Bool) verifierHashCalls := by
  rw [Security.verify_eq_layers]
  refine (HashBound.messageDigest _ _ _ _).bind
    (b := forsTrees * (1 + forsHeight) + 1 + layersHashCalls numLayers) (fun digest => ?_)
    (by rw [layersHashCalls_all, verifierHashCalls]; omega)
  refine (HashBound.forsRecover _ _ _ _).bind (b := layersHashCalls numLayers) (fun key => ?_) le_rfl
  refine (HashBound.verifyLayers _ _ _ _ _).bind (b := 0) (fun value => ?_) (Nat.add_zero _).le
  cases value <;> exact hashBound_pure _ _

/-- With 28 index bits in 3 layers and FORS of 16 trees of height 10, a verification makes 812 hash calls:
`1 + 16 · 11 + 1 + 3 · (2 + 200) + 28`. -/
theorem verifierHashCalls_h28 (hH : totalHeight = 28) (hd : numLayers = 3) (hk : forsTrees = 16)
    (ha : forsHeight = 10) : verifierHashCalls = 812 := by
  rw [verifierHashCalls, Configurations.digestCalls_of 1 hH hk ha (by intro B _ _; omega), hH, hd, hk, ha,
    Configurations.verifierChainSteps_of_340]

end leanSphincs.Security
