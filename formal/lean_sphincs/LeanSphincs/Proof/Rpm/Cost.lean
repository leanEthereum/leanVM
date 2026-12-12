module

public import LeanSphincs.Proof.Rpm.TwoHashes
public import LeanSphincs.Proof.Transfer.AdvBudget
public import LeanSphincs.Proof.Scheme.VerificationCost
public import LeanSphincs.Proof.Scheme.Lemmas
public import LeanSphincs.Proof.Classification.Verifier
public import LeanSphincs.Proof.Scheme.Domains
public import LeanSphincs.Proof.Reduction.ShortInputs

@[expose] public section

/-! Worst-case bounds, on every path, on the Keccak-f permutations of key generation, the signer and the
verifier. A Keccak-256 hash of `n` bytes costs `⌊n / 136⌋ + 1`; a SHAKE256 call costs one more per block of
136 bytes read after the first. Grinding, the WOTS+C counters and the chain walks are charged in full. -/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer Finset

namespace leanSphincs.Rpm.Cost

variable [Params]

open Concrete leanSphincs.Cost

/-! ## The weight and its algebra -/

def perm (x : HashInput) : ℕ := callCost x.length

/-- Oracles `spec` with a weight under which a Keccak-256 call of `x` costs `⌊|x| / 136⌋ + 1`. -/
class KeccakWeight {ι : Type} (spec : OracleSpec.{0, 0} ι) [HasQuery HashSpec (OracleComp spec)] where
  weight : ι → ℕ
  oracleHash_cost : ∀ x : HashInput,
    QueryCostAtMost (Concrete.oracleHash x : OracleComp spec HashOutput) weight (callCost x.length)

instance : KeccakWeight HashSpec where
  weight := perm
  oracleHash_cost x := by
    simp only [Concrete.oracleHash, HasQuery.query]
    exact isWeightBound_query perm x

instance : KeccakWeight TwoHash where
  weight := hashPermutationCost ShakeRead.bytes
  oracleHash_cost x := by
    simp only [Concrete.oracleHash, HasQuery.query]
    exact isWeightBound_query (hashPermutationCost ShakeRead.bytes) (.inl x)

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} [HasQuery HashSpec (OracleComp spec)]
  [KeccakWeight spec]

/-- `oa` makes at most `C` permutation calls on every path. -/
abbrev CostAtMost {α : Type} (oa : OracleComp spec α) (C : ℕ) : Prop :=
  QueryCostAtMost oa (KeccakWeight.weight spec) C

theorem CostAtMost.pure {α : Type} (a : α) (C : ℕ) :
    CostAtMost (pure a : OracleComp spec α) C := trivial

theorem CostAtMost.bind {α β : Type} {oa : OracleComp spec α} {ob : α → OracleComp spec β}
    {a b c : ℕ} (ha : CostAtMost oa a) (hb : ∀ x, CostAtMost (ob x) b) (hc : a + b ≤ c) :
    CostAtMost (oa >>= ob) c :=
  (Common.QueryCostAtMost.bind ha hb).mono hc

theorem CostAtMost.mono {α : Type} {oa : OracleComp spec α} {a b : ℕ} (h : CostAtMost oa a)
    (hab : a ≤ b) : CostAtMost oa b :=
  Common.QueryCostAtMost.mono h hab

theorem CostAtMost.oracleHash (input : HashInput) :
    CostAtMost (Concrete.oracleHash input : OracleComp spec HashOutput)
      (callCost input.length) :=
  KeccakWeight.oracleHash_cost input

theorem CostAtMost.tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    CostAtMost (Concrete.tweakableHash parameter domain payload : OracleComp spec Digest)
      (callCost (hashBytes + 22 + payload.length)) := by
  unfold Concrete.tweakableHash
  refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
  rw [tweakableHashInput_length]
  omega

theorem CostAtMost.sequenceFin {α : Type} {n : ℕ} (computation : Fin n → OracleComp spec α)
    (c : Fin n → ℕ) (h : ∀ i, CostAtMost (computation i) (c i)) :
    CostAtMost (Concrete.sequenceFin computation) (∑ i, c i) := by
  induction n with
  | zero => exact CostAtMost.pure _ _
  | succ n ih =>
      rw [Concrete.sequenceFin, Fin.sum_univ_succ]
      exact (h 0).bind (fun _ ↦ (ih _ _ fun i ↦ h i.succ).bind (fun _ ↦ CostAtMost.pure _ 0)
        (Nat.add_zero _).le) le_rfl

theorem CostAtMost.sequenceFin_const {α : Type} {n : ℕ}
    (computation : Fin n → OracleComp spec α) (c : ℕ) (h : ∀ i, CostAtMost (computation i) c) :
    CostAtMost (Concrete.sequenceFin computation) (n * c) := by
  have := CostAtMost.sequenceFin computation (fun _ ↦ c) h
  simpa using this

theorem sum_range_le_of_double (f : ℕ → ℕ) (hf : ∀ l, 2 * f l ≤ f (l + 1)) :
    ∀ K, ∑ l ∈ range K, f l ≤ f K
  | 0 => by simp
  | K + 1 => by
      rw [sum_range_succ]
      have := sum_range_le_of_double f hf K
      have := hf K
      omega

/-! ## The costs, in permutation calls -/

/-- A SHAKE256 derivation `P ‖ ADRS ‖ S`, `n + 54` bytes, read to `read`. -/
def shakeCost (read : ShakeRead) : ℕ := shakeCallCost (hashBytes + 54) read
/-- A chain step or a FORS leaf, `2 n + 22` bytes. -/
def chainStepCost : ℕ := callCost (hashBytes + 22 + hashBytes)
/-- A node of a tree or of a FORS tree, `3 n + 22` bytes. -/
def treeNodeHashCost : ℕ := callCost (hashBytes + 22 + 2 * hashBytes)
/-- A WOTS+C public key over the `v` chain ends, `n + 22 + n v` bytes. -/
def leafCost : ℕ := callCost (hashBytes + 22 + hashBytes * numChains)
/-- The FORS key over the `k` roots, `n + 22 + n k` bytes. -/
def rootsCost : ℕ := callCost (hashBytes + 22 + hashBytes * forsTrees)
/-- An encoding of an `n`-byte message, `2 n + 26` bytes. -/
def encodeCost : ℕ := callCost (hashBytes + 22 + (hashBytes + 4))
/-- A digest call, `3 n + 78` bytes. -/
def digestCallCost : ℕ := callCost (3 * hashBytes + 78)
/-- The randomizer `SK.prf ‖ P ‖ M′`, `n + 110` bytes. -/
def randomizerCost : ℕ := callCost (hashBytes + 110)

def chainsCost : ℕ := numChains * ((chainLength - 1) * chainStepCost)
/-- The chain starts of a one-time key: one SHAKE256 derivation, read to `n v` bytes. -/
def secretsCost : ℕ := shakeCost .chains
def otsKeyCost : ℕ := secretsCost + chainsCost

/-- A node of a tree at level `l`: `2^l` one-time keys and leaves, `2^l - 1` nodes. -/
def treeNodeCost : ℕ → ℕ
  | 0 => otsKeyCost + leafCost
  | l + 1 => 2 * treeNodeCost l + treeNodeHashCost

def surrogatesCost (lay : Layer) : ℕ :=
  if keptHeight lay < layerHeight lay then shakeCost .surrogates else 0

def treeRootCost (lay : Layer) : ℕ :=
  surrogatesCost lay + treeNodeCost (keptHeight lay) +
    (layerHeight lay - keptHeight lay) * treeNodeHashCost

/-- Key generation: the key derivation (`P` and `SK.prf`) and the root of the top layer. -/
def keygenCost : ℕ := shakeCost .keys + treeRootCost topLayer

/-! ## Key generation -/

theorem CostAtMost.deriveSecrets (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    CostAtMost (leanSphincs.deriveSecrets read parameter domain seed :
      OracleComp TwoHash ShakeOutput) (shakeCost read) := by
  unfold leanSphincs.deriveSecrets
  have : QueryCostAtMost (HasQuery.query (spec := ShakeCallSpec)
      (keygenHashInput parameter domain seed, read) : OracleComp TwoHash ShakeOutput)
      (hashPermutationCost ShakeRead.bytes)
      ((keygenHashInput parameter domain seed).length / 136 + 1 + (read.bytes - 1) / 136) := by
    simp only [HasQuery.query]
    exact isWeightBound_query (hashPermutationCost ShakeRead.bytes) (.inr _)
  rw [Security.keygenHashInput_length'] at this
  have e : shakeCost read = (hashBytes + 54) / 136 + 1 + (read.bytes - 1) / 136 := by
    simp [shakeCost, shakeCallCost, callCost, ShakeRead.blocks]
  rw [e]
  exact this

theorem CostAtMost.chainWalk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start : ℕ) :
    ∀ steps value, CostAtMost (Concrete.chainWalk parameter lay tree leaf chainIdx start steps value :
      OracleComp spec Digest) (steps * chainStepCost)
  | 0, value => CostAtMost.pure _ _
  | steps + 1, value => by
      rw [Concrete.chainWalk]
      refine (CostAtMost.chainWalk parameter lay tree leaf chainIdx start steps value).bind
        (b := chainStepCost) (fun previous ↦ ?_) (by rw [Nat.succ_mul])
      split
      · have := CostAtMost.tweakableHash (spec := spec) parameter
          (.chain lay tree leaf chainIdx ⟨start + steps, by omega⟩) (bytesLE hashBytes previous)
        rwa [Security.Short.bytes16_length] at this
      · exact CostAtMost.pure _ _

theorem CostAtMost.otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    CostAtMost (Seeded.otsSecrets parameter lay tree leaf seed :
      OracleComp TwoHash (ChainIndex → Digest)) secretsCost := by
  unfold Seeded.otsSecrets
  exact (CostAtMost.deriveSecrets _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) (by simp [secretsCost])

theorem CostAtMost.oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    CostAtMost (Seeded.oneTimePublicKey parameter lay tree leaf seed :
      OracleComp TwoHash (ChainIndex → Digest)) otsKeyCost := by
  unfold Seeded.oneTimePublicKey
  exact (CostAtMost.otsSecrets _ _ _ _ _).bind
    (fun _ ↦ CostAtMost.sequenceFin_const _ _ fun _ ↦ CostAtMost.chainWalk _ _ _ _ _ _ _ _)
    (by simp [otsKeyCost, chainsCost])

theorem CostAtMost.leafHash (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (endpoints : ChainIndex → Digest) :
    CostAtMost (Concrete.leafHash parameter lay tree leaf endpoints : OracleComp spec Digest)
      leafCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter (.leaf lay tree leaf) (leafPayload endpoints)
  rwa [Security.Short.leafPayload_length] at this

theorem CostAtMost.nodeHash (parameter : PublicParameter) (domain : HashDomain) (left right : Digest) :
    CostAtMost (Concrete.tweakableHash parameter domain (nodePayload left right) :
      OracleComp spec Digest) treeNodeHashCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter domain (nodePayload left right)
  rwa [Security.Short.nodePayload_length] at this

theorem CostAtMost.treeNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, CostAtMost
      (Seeded.treeNode parameter lay tree seed level nodeIdx : OracleComp TwoHash Digest)
      (treeNodeCost level)
  | 0, nodeIdx => by
      rw [Seeded.treeNode]
      exact (CostAtMost.oneTimePublicKey _ _ _ _ _).bind (fun _ ↦ CostAtMost.leafHash _ _ _ _ _)
        le_rfl
  | level + 1, nodeIdx => by
      rw [Seeded.treeNode]
      exact (CostAtMost.treeNode parameter lay tree seed level _).bind (fun _ ↦
        (CostAtMost.treeNode parameter lay tree seed level _).bind (fun _ ↦
          CostAtMost.nodeHash _ _ _ _) le_rfl) (by simp [treeNodeCost]; omega)

theorem CostAtMost.treeNodes (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) : ∀ level nodeIdx, CostAtMost
      (Seeded.treeNodes parameter lay tree seed level nodeIdx :
        OracleComp TwoHash (Digest × (ℕ → ℕ → Digest))) (treeNodeCost level)
  | 0, nodeIdx => by
      rw [Seeded.treeNodes]
      exact (CostAtMost.oneTimePublicKey _ _ _ _ _).bind (fun _ ↦
        (CostAtMost.leafHash _ _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl) le_rfl
  | level + 1, nodeIdx => by
      rw [Seeded.treeNodes]
      exact (CostAtMost.treeNodes parameter lay tree seed level _).bind (fun _ ↦
        (CostAtMost.treeNodes parameter lay tree seed level _).bind (fun _ ↦
          (CostAtMost.nodeHash _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl) le_rfl)
        (by simp [treeNodeCost]; omega)

theorem CostAtMost.surrogates (parameter : PublicParameter) (seed : MasterSeed) (lay : Layer) :
    CostAtMost (Seeded.surrogates parameter seed lay : OracleComp TwoHash (ℕ → Digest))
      (surrogatesCost lay) := by
  unfold Seeded.surrogates surrogatesCost
  split
  · exact (CostAtMost.deriveSecrets _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl
  · exact CostAtMost.pure _ _

theorem CostAtMost.spineNode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (sibling : ℕ → Digest) (keptRoot : Digest) : ∀ steps, CostAtMost
      (Seeded.spineNode parameter lay tree sibling keptRoot steps : OracleComp spec Digest)
      (steps * treeNodeHashCost)
  | 0 => CostAtMost.pure _ _
  | steps + 1 => by
      rw [Seeded.spineNode]
      exact (CostAtMost.spineNode parameter lay tree sibling keptRoot steps).bind
        (fun _ ↦ CostAtMost.nodeHash _ _ _ _) (by rw [Nat.succ_mul])

theorem CostAtMost.treeRoot (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) :
    CostAtMost (Seeded.treeRoot parameter lay tree seed : OracleComp TwoHash Digest)
      (treeRootCost lay) := by
  unfold Seeded.treeRoot
  exact (CostAtMost.surrogates _ _ _).bind (fun _ ↦
    (CostAtMost.treeNode _ _ _ _ _ _).bind (fun _ ↦ CostAtMost.spineNode _ _ _ _ _ _) le_rfl)
    (by simp only [treeRootCost]; omega)

theorem CostAtMost.keygenFromSeed (seed : MasterSeed) :
    CostAtMost (Seeded.keygenFromSeed seed : OracleComp TwoHash (PublicKey × Seeded.SecretKey))
      keygenCost := by
  unfold Seeded.keygenFromSeed deriveKeys
  exact (CostAtMost.deriveSecrets .keys keyTag .keys seed).bind (fun _ ↦
    (CostAtMost.surrogates _ _ _).bind (fun _ ↦
      (CostAtMost.treeNodes _ _ _ _ _ _).bind (fun _ ↦
        (CostAtMost.spineNode _ _ _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl) le_rfl) le_rfl)
    (by simp only [keygenCost, treeRootCost]; omega)

theorem sum_fin_ite_lt_le (T : ℕ → ℕ) (hT : ∀ l, 2 * T l ≤ T (l + 1)) (H K D : ℕ) :
    ∑ level : Fin H, (if level.val < K then T level.val else D) ≤ T K + H * D := by
  rw [Fin.sum_univ_eq_sum_range (fun l ↦ if l < K then T l else D)]
  have h1 : ∑ l ∈ range H, (if l < K then T l else D) ≤
      ∑ l ∈ range H, ((if l < K then T l else 0) + D) :=
    sum_le_sum fun l _ ↦ by split <;> omega
  have h2 : ∑ l ∈ range H, (if l < K then T l else 0) ≤ ∑ l ∈ range K, T l := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset (fun l hl ↦ by simp at hl ⊢; omega)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at h1
  have := sum_range_le_of_double T hT K
  omega

theorem treeNodeCost_double (l : ℕ) : 2 * treeNodeCost l ≤ treeNodeCost (l + 1) := by
  simp [treeNodeCost]

/-! ## The signer -/

/-- The secrets of a FORS tree: one SHAKE256 derivation, read to `n 2^a` bytes. -/
def forsSecretsCost : ℕ := shakeCost .leaves

def forsNodeCost : ℕ → ℕ
  | 0 => chainStepCost
  | l + 1 => 2 * forsNodeCost l + treeNodeHashCost

theorem forsNodeCost_double (l : ℕ) : 2 * forsNodeCost l ≤ forsNodeCost (l + 1) := by
  simp [forsNodeCost]

def treeOpenCost : ℕ := forsSecretsCost + forsNodeCost forsHeight

def forsKeyCost : ℕ := forsTrees * (forsSecretsCost + forsNodeCost forsHeight) + rootsCost

/-- What a layer's key signs: the root of the tree below, or the FORS key at the bottom. -/
def keyMessageCost (lay : Layer) : ℕ :=
  if h : lay.val + 1 < numLayers then treeRootCost ⟨lay.val + 1, h⟩ else forsKeyCost

/-- A WOTS+C signature: all `encodingAttemptLimit` counters, then the chain starts and the chains. -/
def otsSignCost : ℕ := encodingAttemptLimit * encodeCost + otsKeyCost

/-- A path: the surrogates of the layer and the kept part's nodes (at most a node at level `keptHeight`). -/
def treePathCost (lay : Layer) : ℕ := surrogatesCost lay + treeNodeCost (keptHeight lay)

/-- The path the signer attaches: read from the key at the top layer, computed below. -/
def layerPathCost (lay : Layer) : ℕ := if lay.val = 0 then 0 else treePathCost lay

def signLayerCost (lay : Layer) : ℕ := keyMessageCost lay + otsSignCost + layerPathCost lay

/-- One signature: the randomizer, all the grinding attempts, the digest, the FORS openings, every layer. -/
def signCost : ℕ :=
  randomizerCost + digestAttemptLimit * digestCallCost + digestCalls * digestCallCost +
    forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay

theorem CostAtMost.forsLeafHash (parameter : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (secret : Digest) :
    CostAtMost (Concrete.forsLeafHash parameter index κ leaf secret : OracleComp spec Digest)
      chainStepCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter (.forsLeaf index κ leaf)
    (bytesLE hashBytes secret)
  rwa [Security.Short.bytes16_length] at this

theorem CostAtMost.forsSecrets (parameter : PublicParameter) (index : Index) (κ : FTree)
    (seed : MasterSeed) :
    CostAtMost (Seeded.forsSecrets parameter index κ seed : OracleComp TwoHash (FLeaf → Digest))
      forsSecretsCost := by
  unfold Seeded.forsSecrets
  exact (CostAtMost.deriveSecrets _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0)
    (by simp [forsSecretsCost])

theorem CostAtMost.forsNode (parameter : PublicParameter) (index : Index) (κ : FTree)
    (secrets : FLeaf → Digest) : ∀ level node,
      CostAtMost (Seeded.forsNode parameter index κ secrets level node : OracleComp spec Digest)
        (forsNodeCost level)
  | 0, node => by
      rw [Seeded.forsNode]
      exact CostAtMost.forsLeafHash _ _ _ _ _
  | level + 1, node => by
      rw [Seeded.forsNode]
      refine (CostAtMost.forsNode parameter index κ secrets level _).bind
        (b := forsNodeCost level + treeNodeHashCost)
        (fun _ ↦ (CostAtMost.forsNode parameter index κ secrets level _).bind
          (b := treeNodeHashCost) (fun _ ↦ ?_) le_rfl)
        (by simp only [forsNodeCost]; omega)
      split
      · exact CostAtMost.nodeHash _ _ _ _
      · exact CostAtMost.pure _ _

theorem CostAtMost.treeOpen (parameter : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (seed : MasterSeed) :
    CostAtMost (Seeded.treeOpen parameter index κ leaf seed : OracleComp TwoHash TreeOpening)
      treeOpenCost := by
  unfold Seeded.treeOpen
  refine (CostAtMost.forsSecrets _ _ _ _).bind (b := forsNodeCost forsHeight) (fun _ ↦
    (CostAtMost.sequenceFin _ (fun level : Fin forsHeight ↦ forsNodeCost level.val)
      fun level ↦ CostAtMost.forsNode _ _ _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_) le_rfl
  have h := sum_range_le_of_double forsNodeCost forsNodeCost_double forsHeight
  rw [← Fin.sum_univ_eq_sum_range] at h
  omega

theorem CostAtMost.forsOpen (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (seed : MasterSeed) :
    CostAtMost (Seeded.forsOpen parameter index leaves seed :
      OracleComp TwoHash (FTree → TreeOpening)) (forsTrees * treeOpenCost) :=
  CostAtMost.sequenceFin_const _ _ fun _ ↦ CostAtMost.treeOpen _ _ _ _ _

theorem CostAtMost.forsRootsHash (parameter : PublicParameter) (index : Index)
    (roots : FTree → Digest) :
    CostAtMost (Concrete.forsRootsHash parameter index roots : OracleComp spec ForsKey)
      rootsCost := by
  have := CostAtMost.tweakableHash (spec := spec) parameter (.forsRoots index) (rootsPayload roots)
  rwa [Security.Short.rootsPayload_length] at this

theorem CostAtMost.forsKey (parameter : PublicParameter) (index : Index) (seed : MasterSeed) :
    CostAtMost (Seeded.forsKey parameter index seed : OracleComp TwoHash ForsKey) forsKeyCost := by
  unfold Seeded.forsKey Seeded.forsRoot
  exact (CostAtMost.sequenceFin_const _ _ fun _ ↦ (CostAtMost.forsSecrets _ _ _ _).bind
    (fun _ ↦ CostAtMost.forsNode _ _ _ _ _ _) le_rfl).bind
    (fun _ ↦ CostAtMost.forsRootsHash _ _ _) le_rfl

theorem CostAtMost.encode (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : message.length = hashBytes)
    (counter : Counter) :
    CostAtMost (Concrete.encode parameter lay tree leaf message counter :
      OracleComp spec (Option Encoding)) encodeCost := by
  unfold Concrete.encode
  refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
  have hc : (bytesBE 4 counter).length = 4 := bytesBE_length 4 counter
  rw [tweakableHashInput_length, List.length_append, hc, hmsg]
  simp [encodeCost]

theorem CostAtMost.otsSignFrom (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput)
    (hmsg : message.length = hashBytes) :
    ∀ attempts counter, CostAtMost (Seeded.otsSignFrom parameter lay tree leaf seed message
      attempts counter : OracleComp TwoHash (Option (Counter × (ChainIndex → Digest))))
      (attempts * encodeCost + otsKeyCost)
  | 0, _ => CostAtMost.pure _ _
  | attempts + 1, counter => by
      rw [Seeded.otsSignFrom]
      refine (CostAtMost.encode _ _ _ _ _ hmsg _).bind (b := attempts * encodeCost + otsKeyCost)
        (fun encoding ↦ ?_) (by rw [Nat.succ_mul]; omega)
      cases encoding with
      | none => exact CostAtMost.otsSignFrom parameter lay tree leaf seed message hmsg attempts _
      | some encoding =>
          refine (CostAtMost.otsSecrets _ _ _ _ _).bind (b := chainsCost) (fun _ ↦
            (CostAtMost.sequenceFin_const _ ((chainLength - 1) * chainStepCost) fun chainIdx ↦
              (CostAtMost.chainWalk _ _ _ _ _ _ _ _).mono
                (Nat.mul_le_mul_right _ (by have := (encoding chainIdx).isLt; omega))).bind
              (fun _ ↦ CostAtMost.pure _ 0) (by simp [chainsCost])) ?_
          simp only [otsKeyCost]
          omega

theorem CostAtMost.treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    CostAtMost (Seeded.treePath parameter lay tree seed leaf :
      OracleComp TwoHash (Fin (layerHeight lay) → Digest)) (treePathCost lay) := by
  unfold Seeded.treePath
  refine (CostAtMost.surrogates _ _ _).bind (fun sibling ↦ ?_) le_rfl
  refine (CostAtMost.sequenceFin _ (fun level : Fin (layerHeight lay) ↦
    if level.val < keptHeight lay then treeNodeCost level.val else 0)
      fun level ↦ ?_).mono ?_
  · by_cases h : level.val < keptHeight lay
    · simp only [h, ↓reduceIte]
      exact CostAtMost.treeNode _ _ _ _ _ _
    · simp only [h, ↓reduceIte]
      exact CostAtMost.pure _ _
  · have := sum_fin_ite_lt_le treeNodeCost treeNodeCost_double (layerHeight lay) (keptHeight lay) 0
    simpa using this

theorem CostAtMost.layerPath (secretKey : Seeded.SecretKey) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) :
    CostAtMost (Seeded.layerPath secretKey lay tree leaf :
      OracleComp TwoHash (Fin (layerHeight lay) → Digest)) (layerPathCost lay) := by
  unfold Seeded.layerPath layerPathCost
  split
  · exact CostAtMost.pure _ _
  · exact CostAtMost.treePath _ _ _ _ _

theorem CostAtMost.signLayer (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer) :
    CostAtMost (Seeded.signLayer secretKey index lay :
      OracleComp TwoHash (Option (LayerSignature lay))) (signLayerCost lay) := by
  unfold Seeded.signLayer Seeded.layerMessage Seeded.keyMessage Seeded.otsSign
  dsimp only
  generalize treeIndexAt index lay = tree
  generalize leafIndexAt index lay = leaf
  have hrest : ∀ message : HashInput, message.length = hashBytes →
      CostAtMost (do
        let some (counter, values) ← Seeded.otsSignFrom secretKey.parameter lay tree leaf
          secretKey.seed message encodingAttemptLimit 0 | return none
        let path ← Seeded.layerPath secretKey lay tree leaf
        return some (⟨counter, values, path⟩ : LayerSignature lay) :
        OracleComp TwoHash (Option (LayerSignature lay))) (otsSignCost + layerPathCost lay) := by
    intro message hmsg
    refine (CostAtMost.otsSignFrom _ _ _ _ _ _ hmsg _ _).bind (b := layerPathCost lay)
      (fun result ↦ ?_) le_rfl
    rcases result with _ | ⟨counter, values⟩
    · exact CostAtMost.pure _ _
    · exact (CostAtMost.layerPath _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl
  split
  · next hbelow =>
    simp only [bind_assoc, pure_bind]
    exact (CostAtMost.treeRoot _ _ _ _).bind (fun root ↦ hrest _ (bytesLE_length _ _))
      (by simp [signLayerCost, keyMessageCost, hbelow]; omega)
  · next hbelow =>
    simp only [bind_assoc, pure_bind]
    exact (CostAtMost.forsKey _ _ _).bind (fun key ↦ hrest _ (bytesLE_length _ _))
      (by simp [signLayerCost, keyMessageCost, hbelow]; omega)

theorem CostAtMost.sequenceDep : ∀ {n : ℕ} {α : Fin n → Type}
    (computation : (i : Fin n) → OracleComp spec (Option (α i))) (c : Fin n → ℕ),
    (∀ i, CostAtMost (computation i) (c i)) →
      CostAtMost (Concrete.sequenceDep computation) (∑ i, c i)
  | 0, _, _, _, _ => CostAtMost.pure _ _
  | _ + 1, α, computation, c, h => by
      unfold Concrete.sequenceDep
      rw [Fin.sum_univ_succ]
      refine (h 0).bind (fun head ↦ ?_) le_rfl
      rcases head with _ | head
      · exact CostAtMost.pure _ _
      · refine (CostAtMost.sequenceDep (α := fun i ↦ α i.succ) (fun i ↦ computation i.succ)
          (fun i ↦ c i.succ) fun i ↦ h i.succ).bind (fun tail ↦ ?_) (Nat.add_zero _).le
        rcases tail with _ | tail <;> exact CostAtMost.pure _ _

theorem CostAtMost.messageDigest (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) :
    CostAtMost (Concrete.messageDigest parameter root message randomness :
      OracleComp spec MessageDigest) (digestCalls * digestCallCost) := by
  unfold Concrete.messageDigest
  refine (CostAtMost.sequenceFin_const _ _ fun call ↦ ?_).bind (fun _ ↦ CostAtMost.pure _ 0)
    (Nat.add_zero _).le
  unfold Concrete.messageDigestCall
  have := CostAtMost.oracleHash (spec := spec) (messageDigestInput parameter root message randomness)
  rwa [Security.messageDigestInput_length'] at this

theorem CostAtMost.signDigestLoop (secretKey : Seeded.SecretKey) (message : Message) :
    ∀ attempts randomness,
      CostAtMost (Seeded.signDigestLoop secretKey message attempts randomness :
        OracleComp TwoHash (Option (Randomness × Index))) (attempts * digestCallCost)
  | 0, _ => CostAtMost.pure _ _
  | attempts + 1, randomness => by
      rw [Seeded.signDigestLoop]
      have hattempt : CostAtMost (Seeded.signAttempt secretKey message randomness :
          OracleComp TwoHash (Option Index)) digestCallCost := by
        unfold Seeded.signAttempt Concrete.messageDigestCall
        refine (CostAtMost.oracleHash _).bind (b := 0) (fun _ ↦ ?_) ?_
        · split <;> exact CostAtMost.pure _ 0
        · rw [Security.messageDigestInput_length']
          simp [digestCallCost]
      refine hattempt.bind (b := attempts * digestCallCost) (fun result ↦ ?_)
        (by rw [Nat.succ_mul]; omega)
      rcases result with _ | index
      · exact CostAtMost.signDigestLoop secretKey message attempts _
      · exact CostAtMost.pure _ _

theorem CostAtMost.sign (secretKey : Seeded.SecretKey) (message : Message) :
    CostAtMost (Seeded.sign secretKey message : OracleComp TwoHash (Option Signature)) signCost := by
  have hbase : CostAtMost (leanSphincs.deriveRandomizer secretKey.prf secretKey.parameter message :
      OracleComp TwoHash Randomness) randomizerCost := by
    unfold leanSphincs.deriveRandomizer
    refine (CostAtMost.oracleHash _).bind (fun _ ↦ CostAtMost.pure _ 0) ?_
    rw [Security.randomizerHashInput_length]
    simp [randomizerCost]
  unfold Seeded.sign Concrete.sequenceLayers
  refine hbase.bind (b := digestAttemptLimit * digestCallCost + (digestCalls * digestCallCost +
      (forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay))) (fun base ↦
    (CostAtMost.signDigestLoop _ _ _ _).bind (fun found ↦ ?_) le_rfl)
    (by simp only [signCost]; omega)
  rcases found with _ | ⟨randomness, _⟩
  · exact CostAtMost.pure _ _
  · refine (CostAtMost.messageDigest _ _ _ _).bind
      (b := forsTrees * treeOpenCost + ∑ lay : Layer, signLayerCost lay) (fun digest ↦
      (CostAtMost.forsOpen _ _ _ _).bind (b := ∑ lay : Layer, signLayerCost lay) (fun _ ↦
        (CostAtMost.sequenceDep _ signLayerCost fun lay ↦ CostAtMost.signLayer _ _ _).bind
          (b := 0) (fun layers ↦ ?_) (Nat.add_zero _).le) le_rfl) le_rfl
    rcases layers with _ | layers <;> exact CostAtMost.pure _ _

/-! ## The verifier -/

/-- One layer of a verification: the encoding, every chain walked to its end, the leaf hash and the path. -/
def layerVerifyCost : ℕ :=
  encodeCost + chainsCost + leafCost + maxLayerHeight * treeNodeHashCost

/-- The FORS key an opening reaches: per tree its leaf and `a` nodes, then the hash of the roots. -/
def forsRecoverCost : ℕ := forsTrees * (chainStepCost + forsHeight * treeNodeHashCost) + rootsCost

/-- One verification, of any input: the digest, the FORS key, every layer. -/
def verifierCost : ℕ :=
  digestCalls * digestCallCost + forsRecoverCost + numLayers * layerVerifyCost

theorem CostAtMost.forsFold (parameter : PublicParameter) (index : Index) (κ : FTree)
    (leaf : FLeaf) (path : Fin forsHeight → Digest) : ∀ levels value,
      CostAtMost (Concrete.forsFold parameter index κ leaf path levels value :
        OracleComp spec Digest) (levels * treeNodeHashCost)
  | 0, value => CostAtMost.pure _ _
  | levels + 1, value => by
      rw [Concrete.forsFold]
      refine (CostAtMost.forsFold parameter index κ leaf path levels value).bind
        (b := treeNodeHashCost) (fun current ↦ ?_) (by rw [Nat.succ_mul])
      dsimp only
      split
      · split
        · exact CostAtMost.nodeHash _ _ _ _
        · exact CostAtMost.nodeHash _ _ _ _
      · exact CostAtMost.pure _ _

theorem CostAtMost.forsRecover (parameter : PublicParameter) (index : Index)
    (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    CostAtMost (Concrete.forsRecover parameter index leaves opening : OracleComp spec ForsKey)
      forsRecoverCost := by
  unfold Concrete.forsRecover Concrete.treeRecover
  exact (CostAtMost.sequenceFin_const _ _ fun _ ↦ (CostAtMost.forsLeafHash _ _ _ _ _).bind
    (fun _ ↦ CostAtMost.forsFold _ _ _ _ _ _ _) le_rfl).bind
    (fun _ ↦ CostAtMost.forsRootsHash _ _ _) le_rfl

theorem CostAtMost.treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : ℕ → Digest) : ∀ levels value,
      CostAtMost (Concrete.treeFold parameter lay tree leaf path levels value :
        OracleComp spec Digest) (levels * treeNodeHashCost)
  | 0, value => CostAtMost.pure _ _
  | levels + 1, value => by
      rw [Concrete.treeFold]
      refine (CostAtMost.treeFold parameter lay tree leaf path levels value).bind
        (b := treeNodeHashCost) (fun current ↦ ?_) (by rw [Nat.succ_mul])
      dsimp only
      split
      · exact CostAtMost.nodeHash _ _ _ _
      · exact CostAtMost.nodeHash _ _ _ _

theorem CostAtMost.otsLeaf (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) (hmsg : message.length = hashBytes)
    (counter : Counter) (values : ChainIndex → Digest) :
    CostAtMost (Concrete.otsLeaf parameter lay tree leaf message counter values :
      OracleComp spec (Option Digest)) (encodeCost + chainsCost + leafCost) := by
  unfold Concrete.otsLeaf
  refine (CostAtMost.encode _ _ _ _ _ hmsg _).bind (b := chainsCost + leafCost)
    (fun encoding ↦ ?_) (by omega)
  cases encoding with
  | none => exact CostAtMost.pure _ _
  | some encoding =>
      exact (CostAtMost.sequenceFin_const _ ((chainLength - 1) * chainStepCost) fun chainIdx ↦
        (CostAtMost.chainWalk _ _ _ _ _ _ _ _).mono
          (Nat.mul_le_mul_right _ (by omega))).bind
        (fun _ ↦ (CostAtMost.leafHash _ _ _ _ _).bind (fun _ ↦ CostAtMost.pure _ 0) le_rfl)
        (by simp [chainsCost])

theorem CostAtMost.verifyLayers (parameter : PublicParameter) (index : Index)
    (signature : Signature) : ∀ (n : ℕ) (message : HashInput), message.length = hashBytes →
      CostAtMost (Concrete.verifyLayers parameter index signature n message :
        OracleComp spec (Option Digest)) (n * layerVerifyCost)
  | 0, _, _ => CostAtMost.pure _ _
  | n + 1, message, hmsg => by
      rw [Concrete.verifyLayers]
      split
      · next hlayer =>
        refine (CostAtMost.otsLeaf _ _ _ _ _ hmsg _ _).bind
          (b := maxLayerHeight * treeNodeHashCost + n * layerVerifyCost) (fun value ↦ ?_)
          (by simp only [layerVerifyCost, Nat.succ_mul]; omega)
        cases value with
        | none => exact CostAtMost.pure _ _
        | some value =>
            refine ((CostAtMost.treeFold _ _ _ _ _ _ value).mono
              (Nat.mul_le_mul_right _ (layerHeight_le _))).bind
              (b := n * layerVerifyCost) (fun root ↦ ?_) le_rfl
            split
            · exact CostAtMost.pure _ _
            · exact CostAtMost.verifyLayers parameter index signature n _ (bytesLE_length _ _)
      · exact CostAtMost.pure _ _

theorem CostAtMost.verify (publicKey : PublicKey) (message : Message) (signature : Signature) :
    CostAtMost (Concrete.verify publicKey message signature : OracleComp HashSpec Bool)
      verifierCost := by
  rw [Security.verify_eq_layers]
  refine (CostAtMost.messageDigest _ _ _ _).bind
    (b := forsRecoverCost + numLayers * layerVerifyCost) (fun digest ↦ ?_)
    (by simp only [verifierCost]; omega)
  refine (CostAtMost.forsRecover _ _ _ _).bind (b := numLayers * layerVerifyCost)
    (fun key ↦ ?_) le_rfl
  refine (CostAtMost.verifyLayers _ _ _ _ _ (bytesLE_length _ _)).bind (b := 0)
    (fun value ↦ ?_) (Nat.add_zero _).le
  cases value <;> exact CostAtMost.pure _ _

/-! ## The algorithms with the two hashes, and over `π` -/

theorem simulateQ_keccakOnly_cost {α : Type} {X : OracleComp HashSpec α} {C : ℕ}
    (h : CostAtMost (spec := HashSpec) X C) :
    QueryCostAtMost (simulateQ keccakOnly X) (hashPermutationCost ShakeRead.bytes) C :=
  isWeightBound_simulateQ _ _ _
    (fun x ↦ isWeightBound_query (hashPermutationCost ShakeRead.bytes) (.inl x)) h

/-- Key generation over `π` makes at most `keygenCost` permutation calls on every path. -/
theorem rpm_keygen_cost (seed : MasterSeed) :
    QueryCostAtMost (rpmScheme.generateKeys seed) permutationCallCost keygenCost := by
  rw [rpmScheme_generateKeys]
  exact simulateQ_twoHashOverPermutation_cost _ _ _ (CostAtMost.keygenFromSeed seed)

/-- The signer over `π` makes at most `signCost` permutation calls per request, on every path. -/
theorem rpm_sign_cost (sk : Seeded.SecretKey) (message : Message) :
    QueryCostAtMost (rpmScheme.sign sk message) permutationCallCost signCost := by
  rw [rpmScheme_sign]
  exact simulateQ_twoHashOverPermutation_cost _ _ _ (CostAtMost.sign sk message)

/-- The verifier over `π` makes at most `verifierCost` permutation calls on every path. -/
theorem rpm_verify_cost (pk : PublicKey) (message : Message) (signature : Signature) :
    QueryCostAtMost (rpmScheme.verify pk message signature) permutationCallCost verifierCost := by
  rw [rpmScheme_verify]
  exact simulateQ_twoHashOverPermutation_cost _ _ _
    (simulateQ_keccakOnly_cost (CostAtMost.verify pk message signature))

end leanSphincs.Rpm.Cost
