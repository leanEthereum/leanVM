module

public import FORS.Scheme.RandomOracle
public import Mathlib.Data.Nat.Bitwise
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.EvalDist.Sum
public import VCVio.EvalDist.ProbabilityBounds
public import Mathlib.Data.BitVec

/-!
# Position

In parts:

* Recovery: what the signer produces, the verifier accepts
* Pruning
* Exhausting a search
* The counter search
* Uniform
* Digest view
* What one encoding trial rejects
* Domains
* Landing
* Correctness
* Landed digest
* Verification cost
* Encoding
* Tree
* Chain
* Fors
* Verifier
* Wots
* Hidden
* Signature
* Configurations
* Price
* Position
-/

@[expose] public section

/-!
## Recovery: what the signer produces, the verifier accepts

One-time recovery returns the leaf the signer built,
and each FORS path returns its node. Scheme/Pruning.lean adds the surrogate spine;
Scheme/Correctness.lean composes these facts into signer/verifier correctness.

Everything is deterministic once the oracle is fixed, so the whole file works under an answer
function `f`: `evalWithAnswerFn f` reads each algorithm as a plain function of the seed. Nothing
here is probabilistic, and nothing depends on the answers being uniform.
-/

open OracleComp

namespace FORS.Completeness

variable [Params]

open Concrete Seeded

-- the attempt limits are `2 ^ 32`; unfolding them unfolds the loops that many times
attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

variable (f : QueryImpl HashSpec Id)

/-! ## Evaluating the hash wrappers -/

@[simp] theorem eval_oracleHash (input : HashInput) :
    evalWithAnswerFn f (oracleHash input : OracleComp HashSpec HashOutput) = f input := by
  simp only [oracleHash, HasQuery.query]
  exact simulateQ_spec_query f input

@[simp] theorem eval_tweakableHash (parameter : PublicParameter) (domain : HashDomain)
    (payload : HashInput) :
    evalWithAnswerFn f (tweakableHash parameter domain payload : OracleComp HashSpec Digest)
      = truncateHash (f (tweakableHashInput parameter domain payload)) := by
  simp [tweakableHash]

@[simp] theorem eval_deriveKey (parameter : PublicParameter) (domain : KeygenDomain)
    (seed : MasterSeed) :
    evalWithAnswerFn f (deriveKey parameter domain seed : OracleComp HashSpec Digest)
      = truncateHash (f (keygenHashInput parameter domain seed)) := by
  simp [deriveKey]

@[simp] theorem eval_sequenceFin {α : Type} {n : Nat} (computation : Fin n → OracleComp HashSpec α) :
    evalWithAnswerFn f (sequenceFin computation)
      = fun index => evalWithAnswerFn f (computation index) := by
  induction n with
  | zero => funext index; exact index.elim0
  | succ n ih =>
      funext index
      simp only [sequenceFin, evalWithAnswerFn_bind, evalWithAnswerFn_pure, ih]
      cases index using Fin.cases <;> rfl

/-! ## The chain

Steps compose, so the verifier's half of a chain, walked from the digit the encoding names, reaches
the same endpoint the signer's full walk does. -/

theorem chainWalk_add (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (start a b : Nat) (value : Digest) :
    chainWalk (m := OracleComp HashSpec) parameter lay tree leaf chainIdx start (a + b) value
      = (do
          let mid ← chainWalk (m := OracleComp HashSpec) parameter lay tree leaf chainIdx start a value
          chainWalk parameter lay tree leaf chainIdx (start + a) b mid) := by
  induction b with
  | zero => simp [chainWalk]
  | succ b ih =>
      show chainWalk (m := OracleComp HashSpec) parameter lay tree leaf chainIdx start (a + b + 1) value = _
      simp only [chainWalk, ih, bind_assoc, Nat.add_assoc]

/-- The value the signer's chain reaches after `steps` steps from position `start`. -/
def walk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (start steps : Nat) (value : Digest) : Digest :=
  evalWithAnswerFn f (chainWalk parameter lay tree leaf chainIdx start steps value)

theorem walk_add (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chainIdx : ChainIndex) (start a b : Nat) (value : Digest) :
    walk f parameter lay tree leaf chainIdx start (a + b) value
      = walk f parameter lay tree leaf chainIdx (start + a) b
          (walk f parameter lay tree leaf chainIdx start a value) := by
  simp only [walk, chainWalk_add, evalWithAnswerFn_bind]

/-- The verifier's recovery of a signed chain value reaches the public endpoint. -/
theorem eval_recoverChain_walk (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (digit : Digit) (secret : Digest) :
    evalWithAnswerFn f (recoverChain parameter lay tree leaf chainIdx digit
        (walk f parameter lay tree leaf chainIdx 0 digit.val secret))
      = walk f parameter lay tree leaf chainIdx 0 (chainLength - 1) secret := by
  have hdigit : digit.val ≤ chainLength - 1 := Nat.le_of_lt_succ digit.isLt
  have hsplit : chainLength - 1 = digit.val + (chainLength - 1 - digit.val) :=
    (Nat.add_sub_cancel' hdigit).symm
  rw [show walk f parameter lay tree leaf chainIdx 0 (chainLength - 1) secret
      = walk f parameter lay tree leaf chainIdx 0 (digit.val + (chainLength - 1 - digit.val)) secret
      from by rw [← hsplit]]
  rw [walk_add, Nat.zero_add]
  rfl

/-! ## The one-time signature

The signer walks each chain to the digit the encoding names; the verifier walks the rest. -/

/-- One chain's secret, as the seed derives it: its own derivation. -/
def otsSecret (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (chainIdx : ChainIndex) : Digest :=
  evalWithAnswerFn f (otsStart parameter lay tree leaf chainIdx seed : OracleComp HashSpec Digest)

theorem otsSecret_eq (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (chainIdx : ChainIndex) :
    otsSecret f parameter lay tree leaf seed chainIdx =
      truncateHash (f (keygenHashInput parameter (.ots lay tree leaf chainIdx) seed)) := by
  simp only [otsSecret, otsStart, eval_deriveKey]

/-- The 72 derivations of a one-time key give the secret of each of its 72 chains. -/
@[simp] theorem eval_otsSecrets (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    evalWithAnswerFn f (otsSecrets parameter lay tree leaf seed : OracleComp HashSpec (ChainIndex → Digest))
      = otsSecret f parameter lay tree leaf seed := by
  funext chainIdx
  simp only [otsSecrets, otsSecret_eq, eval_sequenceFin, eval_deriveKey]

/-- One chain's public endpoint. -/
def otsEndpoint (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) (chainIdx : ChainIndex) : Digest :=
  walk f parameter lay tree leaf chainIdx 0 (chainLength - 1)
    (otsSecret f parameter lay tree leaf seed chainIdx)

@[simp] theorem eval_oneTimePublicKey (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) :
    evalWithAnswerFn f (oneTimePublicKey parameter lay tree leaf seed
        : OracleComp HashSpec (ChainIndex → Digest))
      = otsEndpoint f parameter lay tree leaf seed := by
  funext chainIdx
  simp only [oneTimePublicKey, otsEndpoint, walk, eval_sequenceFin,
    evalWithAnswerFn_bind, eval_otsSecrets]

/-- What a successful counter search produced: the counter encodes the message, and every chain value is the signer's partial walk from the derived secret. -/
theorem otsSignFrom_spec (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) :
    ∀ (attempts start : Nat) {counter : Counter} {values : ChainIndex → Digest},
      evalWithAnswerFn f (otsSignFrom parameter lay tree leaf seed message attempts start
          : OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) = some (counter, values) →
      ∃ encoding, evalWithAnswerFn f (encode parameter lay tree leaf message counter
            : OracleComp HashSpec (Option Encoding)) = some encoding ∧
        ∀ chainIdx, values chainIdx = walk f parameter lay tree leaf chainIdx 0
          (encoding chainIdx).val (otsSecret f parameter lay tree leaf seed chainIdx) := by
  intro attempts
  induction attempts with
  | zero => intro start counter values h; simp [otsSignFrom] at h
  | succ attempts ih =>
      intro start counter values h
      rw [otsSignFrom, evalWithAnswerFn_bind] at h
      cases hencode : evalWithAnswerFn f (encode parameter lay tree leaf message
          (BitVec.ofNat counterBits start) : OracleComp HashSpec (Option Encoding)) with
      | none => rw [hencode] at h; exact ih (start + 1) h
      | some encoding =>
          rw [hencode] at h
          simp only [eval_sequenceFin, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨hcounter, hvalues⟩ := h
          refine ⟨encoding, ?_, ?_⟩
          · rw [← hcounter]; exact hencode
          · intro chainIdx
            rw [← hvalues]
            simp only [walk, eval_otsSecrets]

/-- The verifier's leaf is the leaf the signer's tree was built from. -/
theorem eval_otsLeaf_of_otsSign (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (seed : MasterSeed) (message : HashInput) {counter : Counter}
    {values : ChainIndex → Digest}
    (h : evalWithAnswerFn f (otsSign parameter lay tree leaf seed message
        : OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) = some (counter, values)) :
    evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values
        : OracleComp HashSpec (Option Digest))
      = some (evalWithAnswerFn f (leafHash parameter lay tree leaf
          (otsEndpoint f parameter lay tree leaf seed) : OracleComp HashSpec Digest)) := by
  obtain ⟨encoding, hencode, hvalues⟩ :=
    otsSignFrom_spec f parameter lay tree leaf seed message encodingAttemptLimit 0 h
  have hendpoints : (fun chainIdx => evalWithAnswerFn f
      (recoverChain parameter lay tree leaf chainIdx (encoding chainIdx) (values chainIdx)
        : OracleComp HashSpec Digest))
      = otsEndpoint f parameter lay tree leaf seed := by
    funext chainIdx
    rw [hvalues chainIdx, eval_recoverChain_walk]
    rfl
  rw [otsLeaf, evalWithAnswerFn_bind, hencode]
  simp only [eval_sequenceFin, evalWithAnswerFn_bind, evalWithAnswerFn_pure, hendpoints]

/-! ## A layer's Merkle tree

The signer's authentication path is the sibling at every level, so folding the signed leaf through
it climbs the honest tree: one level at a time, the pair the verifier hashes is exactly the pair the
signer's node hashed. -/

private theorem even_parts (value : Nat) (hbit : value.testBit 0 = false) :
    value = 2 * (value / 2) ∧ Nat.xor value 1 = 2 * (value / 2) + 1 := by
  have heven : Even value := Nat.even_iff.mpr (Nat.mod_two_eq_zero_iff_testBit_zero.mpr hbit)
  have hmod : value % 2 = 0 := Nat.even_iff.mp heven
  refine ⟨by omega, ?_⟩
  show value ^^^ 1 = _
  rw [Nat.xor_one_of_even heven]
  omega

private theorem odd_parts (value : Nat) (hbit : value.testBit 0 = true) :
    value = 2 * (value / 2) + 1 ∧ Nat.xor value 1 = 2 * (value / 2) := by
  have hodd : Odd value := Nat.odd_iff.mpr (Nat.mod_two_eq_one_iff_testBit_zero.mpr hbit)
  have hmod : value % 2 = 1 := Nat.odd_iff.mp hodd
  refine ⟨by omega, ?_⟩
  show value ^^^ 1 = _
  rw [Nat.xor_one_of_odd hodd]
  omega

private theorem testBit_div_pow (value level : Nat) :
    (value / 2 ^ level).testBit 0 = value.testBit level := by
  simpa only [Nat.zero_add] using (Nat.testBit_add value 0 level).symm

private theorem parts_odd (value level : Nat) (hbit : value.testBit level = true) :
    value / 2 ^ level = 2 * (value / 2 ^ (level + 1)) + 1
      ∧ Nat.xor (value / 2 ^ level) 1 = 2 * (value / 2 ^ (level + 1)) := by
  have hdiv : value / 2 ^ (level + 1) = value / 2 ^ level / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  exact odd_parts (value / 2 ^ level) (by rw [testBit_div_pow, hbit])

private theorem parts_even (value level : Nat) (hbit : value.testBit level = false) :
    value / 2 ^ level = 2 * (value / 2 ^ (level + 1))
      ∧ Nat.xor (value / 2 ^ level) 1 = 2 * (value / 2 ^ (level + 1)) + 1 := by
  have hdiv : value / 2 ^ (level + 1) = value / 2 ^ level / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [hdiv]
  exact even_parts (value / 2 ^ level) (by rw [testBit_div_pow, hbit])

theorem leafOfNat_val (leaf : LeafIndex) : leafOfNat leaf.val = leaf :=
  Fin.ext (Nat.mod_eq_of_lt leaf.isLt)

/-- The honest value at a node of a layer's tree. -/
def node (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (seed : MasterSeed)
    (level nodeIdx : Nat) : Digest :=
  evalWithAnswerFn f (Seeded.treeNode parameter lay tree seed level nodeIdx)

theorem node_succ (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (level nodeIdx : Nat) :
    node f parameter lay tree seed (level + 1) nodeIdx
      = truncateHash (f (tweakableHashInput parameter (.node lay tree (level + 1) nodeIdx)
          (nodePayload (node f parameter lay tree seed level (2 * nodeIdx))
            (node f parameter lay tree seed level (2 * nodeIdx + 1))))) := by
  simp only [node, Seeded.treeNode, evalWithAnswerFn_bind, eval_tweakableHash]

theorem node_zero (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) :
    node f parameter lay tree seed 0 leaf.val
      = evalWithAnswerFn f (leafHash parameter lay tree leaf
          (otsEndpoint f parameter lay tree leaf seed) : OracleComp HashSpec Digest) := by
  simp only [node, Seeded.treeNode, evalWithAnswerFn_bind, leafOfNat_val, eval_oneTimePublicKey]

/-- Folding the honest leaf through the honest siblings reaches the honest node above it. -/
theorem eval_treeFold_path (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (path : Nat → Digest) :
    ∀ levels : Nat, (∀ level, level < levels →
        path level = node f parameter lay tree seed level (Nat.xor (leaf.val / 2 ^ level) 1)) →
      evalWithAnswerFn f (treeFold parameter lay tree leaf path levels
          (node f parameter lay tree seed 0 leaf.val) : OracleComp HashSpec Digest)
        = node f parameter lay tree seed levels (leaf.val / 2 ^ levels) := by
  intro levels
  induction levels with
  | zero => intro _; simp [treeFold]
  | succ levels ih =>
      intro hpath
      rw [treeFold, evalWithAnswerFn_bind,
        ih (fun level hlevel => hpath level (Nat.lt_succ_of_lt hlevel))]
      rw [hpath levels (Nat.lt_succ_self levels), node_succ]
      cases hbit : leaf.val.testBit levels with
      | true =>
          obtain ⟨hcur, hsib⟩ := parts_odd leaf.val levels hbit
          simp only [ite_true, eval_tweakableHash]
          rw [hsib, hcur]
      | false =>
          obtain ⟨hcur, hsib⟩ := parts_even leaf.val levels hbit
          simp only [Bool.false_eq_true, ite_false, eval_tweakableHash]
          rw [hsib, hcur]

/-! ## FORS

The opened secret hashes to the honest leaf, the fold climbs the honest tree up to its root, and
`T_k` of the `k` roots is the FORS public key the bottom layer signed. -/

section Tree

variable (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed)

/-- The secret of a FORS leaf, as the seed derives it. -/
def forsSecretValue (leaf : FLeaf) : Digest :=
  evalWithAnswerFn f (Seeded.forsSecret parameter index κ leaf seed : OracleComp HashSpec Digest)

theorem forsSecretValue_eq (leaf : FLeaf) :
    forsSecretValue f parameter index κ seed leaf =
      truncateHash (f (keygenHashInput parameter (.fors index κ leaf) seed)) := by
  simp only [forsSecretValue, Seeded.forsSecret, eval_deriveKey]

/-- The honest value of a FORS node at tree level `level`. -/
def forsNodeValue (level node : Nat) : Digest :=
  evalWithAnswerFn f (Seeded.forsNode parameter index κ seed level node : OracleComp HashSpec Digest)

/-- The honest leaf of a FORS tree: the hash of its secret. -/
def forsLeafValue (leaf : FLeaf) : Digest :=
  truncateHash (f (tweakableHashInput parameter (.forsLeaf index κ leaf)
    (valueBytes (forsSecretValue f parameter index κ seed leaf))))

private theorem forsNodeValue_zero_mod (node : Nat) :
    forsNodeValue f parameter index κ seed 0 node =
      forsLeafValue f parameter index κ seed ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ := by
  simp only [forsNodeValue, Seeded.forsNode, forsLeafHash, evalWithAnswerFn_bind,
    eval_tweakableHash, forsLeafValue, forsSecretValue]

theorem forsNodeValue_zero (leaf : FLeaf) :
    forsNodeValue f parameter index κ seed 0 leaf.val = forsLeafValue f parameter index κ seed leaf := by
  have hl : (⟨leaf.val % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : FLeaf) = leaf :=
    Fin.ext (Nat.mod_eq_of_lt leaf.isLt)
  rw [forsNodeValue_zero_mod, hl]

theorem forsNodeValue_succ (level node : Nat) (hlevel : level < forsHeight) :
    forsNodeValue f parameter index κ seed (level + 1) node
      = truncateHash (f (tweakableHashInput parameter
          (.forsNode index κ ⟨level, hlevel⟩ ⟨node % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩)
          (nodePayload (forsNodeValue f parameter index κ seed level (2 * node))
            (forsNodeValue f parameter index κ seed level (2 * node + 1))))) := by
  simp only [forsNodeValue, Seeded.forsNode, evalWithAnswerFn_bind, dite_eq_left hlevel, eval_tweakableHash]

/-- Folding the honest leaf through the honest siblings reaches the honest node above it. -/
theorem eval_forsFold_path (leaf : FLeaf) (path : Fin forsHeight → Digest) :
    ∀ levels : Nat, levels ≤ forsHeight →
      (∀ (level : Nat) (hlevel : level < forsHeight), level < levels →
        path ⟨level, hlevel⟩ = forsNodeValue f parameter index κ seed level (Nat.xor (leaf.val / 2 ^ level) 1)) →
      evalWithAnswerFn f (forsFold parameter index κ leaf path levels
          (forsNodeValue f parameter index κ seed 0 leaf.val) : OracleComp HashSpec Digest)
        = forsNodeValue f parameter index κ seed levels (leaf.val / 2 ^ levels) := by
  intro levels
  induction levels with
  | zero => intro _ _; simp [forsFold]
  | succ levels ih =>
      intro hheight hpath
      have hlevels : levels < forsHeight := Nat.lt_of_succ_le hheight
      rw [forsFold, evalWithAnswerFn_bind,
        ih (Nat.le_of_succ_le hheight) (fun level hlevel hlt => hpath level hlevel (Nat.lt_succ_of_lt hlt))]
      rw [dite_eq_left hlevels, hpath levels hlevels (Nat.lt_succ_self levels),
        forsNodeValue_succ f parameter index κ seed levels _ hlevels]
      have hnode : (⟨leaf.val / 2 ^ (levels + 1), Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩ : FLeaf)
          = ⟨leaf.val / 2 ^ (levels + 1) % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt)).symm
      cases hbit : leaf.val.testBit levels with
      | true =>
          obtain ⟨hcur, hsib⟩ := parts_odd leaf.val levels hbit
          simp only [ite_true, eval_tweakableHash, hnode]
          rw [hsib, hcur]
      | false =>
          obtain ⟨hcur, hsib⟩ := parts_even leaf.val levels hbit
          simp only [Bool.false_eq_true, ite_false, eval_tweakableHash, hnode]
          rw [hsib, hcur]

end Tree

section Key

variable (parameter : PublicParameter) (index : Index) (seed : MasterSeed)

/-- The honest root of a FORS tree, its node at level `a`: its part of the FORS key. -/
def rootValue (κ : FTree) : Digest :=
  forsNodeValue f parameter index κ seed forsHeight 0

@[simp] theorem eval_forsPublicKey (roots : ForsKey) :
    evalWithAnswerFn f (forsPublicKey parameter index roots : OracleComp HashSpec Digest)
      = truncateHash (f (tweakableHashInput parameter (.forsRoots index) (rootsPayload roots))) := by
  simp [forsPublicKey]

/-- The FORS public key is `T_k` of the honest roots. -/
theorem forsKey_eq :
    evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (forsPublicKey parameter index fun κ => rootValue f parameter index seed κ
        : OracleComp HashSpec Digest) := by
  simp only [Seeded.forsKey, evalWithAnswerFn_bind, eval_sequenceFin]
  rfl

/-- The honest opening of one tree. -/
theorem eval_treeOpen (κ : FTree) (leaf : FLeaf) :
    evalWithAnswerFn f (Seeded.treeOpen parameter index κ leaf seed : OracleComp HashSpec TreeOpening)
      = ⟨forsSecretValue f parameter index κ seed leaf,
          fun level => forsNodeValue f parameter index κ seed level.val
            (Nat.xor (leaf.val / 2 ^ level.val) 1)⟩ := by
  simp only [Seeded.treeOpen, evalWithAnswerFn_bind, evalWithAnswerFn_pure, eval_sequenceFin]
  rfl

/-- The verifier recovers the honest root of every tree. -/
theorem eval_treeRecover (κ : FTree) (leaf : FLeaf) :
    evalWithAnswerFn f (treeRecover parameter index κ leaf
        (evalWithAnswerFn f (Seeded.treeOpen parameter index κ leaf seed : OracleComp HashSpec TreeOpening))
        : OracleComp HashSpec Digest)
      = rootValue f parameter index seed κ := by
  rw [eval_treeOpen]
  have hleaf : evalWithAnswerFn f (forsLeafHash parameter index κ leaf
      (forsSecretValue f parameter index κ seed leaf) : OracleComp HashSpec Digest) =
      forsNodeValue f parameter index κ seed 0 leaf.val := by
    rw [forsNodeValue_zero, forsLeafHash, eval_tweakableHash]
    rfl
  simp only [treeRecover, evalWithAnswerFn_bind, hleaf]
  rw [eval_forsFold_path f parameter index κ seed leaf _ forsHeight le_rfl (fun level hlevel _ => rfl),
    Nat.div_eq_of_lt leaf.isLt]
  rfl

/-- The verifier recovers the honest roots. -/
theorem eval_forsRecover (leaves : FTree → FLeaf) :
    evalWithAnswerFn f (forsRecover parameter index leaves
        (evalWithAnswerFn f (Seeded.forsOpen parameter index leaves seed
          : OracleComp HashSpec (FTree → TreeOpening))) : OracleComp HashSpec ForsKey)
      = fun κ => rootValue f parameter index seed κ := by
  simp only [forsRecover, Seeded.forsOpen, eval_sequenceFin, eval_treeRecover]

/-- **The verifier recovers the FORS public key the bottom layer signed.** -/
theorem eval_forsPublicKey_forsRecover (leaves : FTree → FLeaf) :
    evalWithAnswerFn f (forsPublicKey parameter index
        (evalWithAnswerFn f (forsRecover parameter index leaves
          (evalWithAnswerFn f (Seeded.forsOpen parameter index leaves seed
            : OracleComp HashSpec (FTree → TreeOpening))) : OracleComp HashSpec ForsKey))
        : OracleComp HashSpec Digest)
      = evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest) := by
  rw [eval_forsRecover, forsKey_eq]

end Key

end FORS.Completeness
end

/-! ## Pruning -/
@[expose] public section

/-!
Correctness of the pruned Merkle path, including the surrogate spine, at every layer: the top
layer's kept subtree and its surrogates, and the whole trees below the top layer (whose kept part
is the whole tree, with no surrogate). The argument holds for every hash function, height and
shape.
-/

open OracleComp

namespace FORS.Completeness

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

theorem keptPosition_of_ne_top (parameter : PublicParameter) (lay : Layer) (h : lay.val ≠ 0) :
    keptPosition parameter lay = 0 := ite_eq_right h

/-- Below the top layer, a leaf of a tree is kept. -/
theorem kept_of_ne_top (parameter : PublicParameter) (lay : Layer) (h : lay.val ≠ 0)
    (leaf : LeafIndex) (hleaf : leaf.val < 2 ^ layerHeight lay) : Kept parameter lay leaf := by
  unfold Kept
  rw [keptHeight_of_ne_top lay h, keptPosition_of_ne_top parameter lay h, Nat.div_eq_of_lt hleaf]

/-- The leaf of a layer on the path of an index lies in its tree. -/
theorem leafIndexAt_lt (index : Index) (lay : Layer) :
    (leafIndexAt index lay).val < 2 ^ layerHeight lay :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

/-- The top layer's leaf of an index is the index without its bits below the top layer. -/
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

/-- Above the bottom layer, the key on the path signs the next tree down the path. -/
theorem childTree_path_above (index : Index) (lay : Layer) (hbelow : lay.val + 1 < numLayers) :
    childTree lay (treeIndexAt index lay) (leafIndexAt index lay) =
      treeIndexAt index ⟨lay.val + 1, hbelow⟩ := by
  apply Fin.ext
  rw [childTree_path]
  simp only [treeIndexAt]
  rw [heightBelow_succ lay hbelow]

/-- At the bottom layer, the key on the path signs the index's own FORS instance. -/
theorem childTree_path_bottom (index : Index) :
    childTree bottomLayer (treeIndexAt index bottomLayer) (leafIndexAt index bottomLayer) = index := by
  apply Fin.ext
  rw [childTree_path]
  simp [heightBelow, bottomLayer]

/-- A landed index keeps its leaf at every layer. -/
theorem kept_leafIndexAt (parameter : PublicParameter) (index : Index) (hland : Landed parameter index)
    (lay : Layer) : Kept parameter lay (leafIndexAt index lay) := by
  by_cases h : lay.val = 0
  · have hl : lay = topLayer := Fin.ext h
    subst hl
    unfold Kept
    rw [leafIndexAt_top, keptHeight_top, Nat.div_div_eq_div_mul, ← pow_add,
      Nat.add_sub_cancel' heightBelow_le_subtree]
    exact hland
  · exact kept_of_ne_top parameter lay h _ (leafIndexAt_lt index lay)

/-- At the top layer, an index's leaf is kept exactly when the index lands. -/
theorem landed_of_kept_top (parameter : PublicParameter) (index : Index)
    (hkept : Kept parameter topLayer (leafIndexAt index topLayer)) : Landed parameter index := by
  unfold Kept at hkept
  rw [leafIndexAt_top, keptHeight_top, Nat.div_div_eq_div_mul, ← pow_add,
    Nat.add_sub_cancel' heightBelow_le_subtree] at hkept
  exact hkept

/-! ### The path -/

theorem eval_treePath (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (level : Fin (layerHeight lay)) :
    evalWithAnswerFn f (Seeded.treePath parameter lay tree seed leaf
        : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) level
      = if level.val < keptHeight lay then
          node f parameter lay tree seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)
        else evalWithAnswerFn f (surrogate parameter seed level.val : OracleComp HashSpec Digest) := by
  simp only [Seeded.treePath, eval_sequenceFin]
  split <;> rfl

/-- The verifier's index above the kept part is the signer's spine index. -/
theorem kept_div (parameter : PublicParameter) (lay : Layer) (leaf : LeafIndex)
    (hkept : Kept parameter lay leaf) (steps : Nat) :
    leaf.val / 2 ^ (keptHeight lay + steps) = keptPosition parameter lay / 2 ^ steps := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, hkept]

/-- The kept part's path followed by the surrogate siblings recovers every node of the spine. -/
theorem eval_treeFold_spine (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (hkept : Kept parameter lay leaf)
    (path : Nat → Digest)
    (hlow : ∀ level, level < keptHeight lay →
      path level = node f parameter lay tree seed level (Nat.xor (leaf.val / 2 ^ level) 1))
    (steps : Nat)
    (hhigh : ∀ t, t < steps → path (keptHeight lay + t) =
      evalWithAnswerFn f (surrogate parameter seed (keptHeight lay + t)
        : OracleComp HashSpec Digest)) :
    evalWithAnswerFn f (treeFold parameter lay tree leaf path (keptHeight lay + steps)
      (node f parameter lay tree seed 0 leaf.val) : OracleComp HashSpec Digest) =
    evalWithAnswerFn f (spineNode parameter lay tree seed steps : OracleComp HashSpec Digest) := by
  induction steps with
  | zero =>
      rw [Nat.add_zero, eval_treeFold_path f parameter lay tree seed leaf path _ hlow]
      rw [hkept]
      rfl
  | succ steps ih =>
      rw [Nat.add_succ, treeFold, evalWithAnswerFn_bind,
        ih (fun t ht => hhigh t (Nat.lt_succ_of_lt ht)), hhigh steps (Nat.lt_succ_self _)]
      have hbit : leaf.val.testBit (keptHeight lay + steps) =
          (keptPosition parameter lay / 2 ^ steps).testBit 0 := by
        rw [← kept_div parameter lay leaf hkept steps]
        simpa only [Nat.zero_add] using Nat.testBit_add leaf.val 0 (keptHeight lay + steps)
      have hidx : leaf.val / 2 ^ (keptHeight lay + steps + 1) =
          keptPosition parameter lay / 2 ^ steps / 2 := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, kept_div parameter lay leaf hkept steps]
      simp only [spineNode, evalWithAnswerFn_bind, hbit, hidx]

/-- A complete pruned authentication path reaches the generated root of the layer's tree. -/
theorem eval_treeFold_pruned_path (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (seed : MasterSeed) (leaf : LeafIndex) (hkept : Kept parameter lay leaf)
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
  rw [treeRoot, ← hsum, Nat.add_sub_cancel_left]
  apply eval_treeFold_spine f parameter lay tree seed leaf hkept path
  · intro level hlevel
    have hlt : level < layerHeight lay := lt_of_lt_of_le hlevel hb
    rw [hpath level hlt, eval_treePath, ite_eq_left hlevel]
  · intro t ht
    have hlt : keptHeight lay + t < layerHeight lay := by omega
    rw [hpath _ hlt, eval_treePath,
      ite_eq_right (show ¬keptHeight lay + t < keptHeight lay by omega)]

end FORS.Completeness
end

@[expose] public section

/-!
## Exhausting a search

Both of the signer's searches walk a sequence of distinct hash inputs and stop at the first answer
that is accepted: the randomizer search over trial numbers, the counter search over counters. This
file bounds the probability that one such search exhausts every trial.

The argument is the lazy random oracle's defining property. An input the cache has never seen is
answered by a uniform draw, so one trial rejects with exactly the share of answers the acceptance
test rejects, and the answer it caches is at an input no later trial visits. Stepping the induction
therefore preserves the freshness hypothesis and multiplies one rejection factor per trial.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Completeness

variable [Params]

variable {β γ : Type}

/-- A search: query `inputs t`, and stop at the first answer the decoder accepts, running `success` on what it decoded. Both of the signer's searches have this shape. -/
def searchLoop (inputs : Nat → HashInput) (decode : HashOutput → Option β)
    (success : Nat → β → OracleComp HashSpec γ) : Nat → Nat → OracleComp HashSpec (Option γ)
  | 0, _ => pure none
  | n + 1, t => do
      let answer ← Concrete.oracleHash (inputs t)
      match decode answer with
      | some value => some <$> success t value
      | none => searchLoop inputs decode success n (t + 1)

/-- The share of answers one trial rejects. -/
noncomputable def failMass (decode : HashOutput → Option β) : ℝ≥0∞ :=
  ((Finset.univ.filter fun u => decode u = none).card : ℝ≥0∞) / (Fintype.card HashOutput : ℝ≥0∞)

/-- The rejection share is the probability that one uniform answer is rejected. -/
theorem failMass_eq_probEvent (decode : HashOutput → Option β) :
    failMass decode = Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[decode u = none] :=
  (SampleableType.prEvent_uniformSample _).symm

/-- A query on an uncached input samples its answer uniformly. -/
theorem fresh_run (input : HashInput) (cache : QueryCache HashSpec) (hfresh : cache input = none)
    {δ : Type} (next : HashOutput × QueryCache HashSpec → ProbComp δ) (p : δ → Prop) :
    Pr{let x ← (randomOracle (spec := HashSpec) input).run cache >>= next}[p x]
      = ∑' u : HashOutput, (Fintype.card HashOutput : ℝ≥0∞)⁻¹
          * Pr{let x ← next (u, cache.cacheQuery input u)}[p x] := by
  rw [randomOracle, QueryImpl.withCaching_run_none _ hfresh, bind_map_left,
    show (uniformSampleImpl (spec := HashSpec) input) = ($ᵗ HashOutput : ProbComp HashOutput)
      from rfl, OracleComp.prEvent_bind_eq_tsum]
  exact tsum_congr fun u => by rw [SampleableType.prEvent_uniformSample_eq_singleton]

/-- A search over fresh inputs, distinct below `bound`, exhausts all `n` trials with probability at most the per-trial rejection share to the `n`. The bound is what the counter search needs: its inputs carry a 32-bit counter, so they repeat only after `2 ^ 32` trials, which is exactly its trial budget. -/
theorem probEvent_searchLoop (inputs : Nat → HashInput) (decode : HashOutput → Option β)
    (success : Nat → β → OracleComp HashSpec γ) (bound : Nat)
    (hinj : ∀ s s', s < bound → s' < bound → inputs s = inputs s' → s = s') :
    ∀ (n t : Nat), t + n ≤ bound → ∀ cache : QueryCache HashSpec,
      (∀ s, t ≤ s → s < bound → cache (inputs s) = none) →
      Pr{let r ← (simulateQ randomOracle (searchLoop inputs decode success n t)).run cache}[r.1 = none]
        ≤ failMass decode ^ n := by
  intro n
  induction n with
  | zero => intro t _ cache _; simp [searchLoop]
  | succ n ih =>
      intro t hbound cache hfresh
      rw [searchLoop]
      simp only [Concrete.oracleHash, HasQuery.query, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind]
      rw [fresh_run (inputs t) cache (hfresh t (Nat.le_refl t) (by omega))]
      have hterm : ∀ u : HashOutput,
          Pr{let r ← ((simulateQ randomOracle
              (match decode u with
                | some value => some <$> success t value
                | none => searchLoop inputs decode success n (t + 1))).run
              (cache.cacheQuery (inputs t) u))}[r.1 = none]
            ≤ (if decode u = none then failMass decode ^ n else 0) := by
        intro u
        cases hu : decode u with
        | some value =>
            simp only [reduceCtorEq, ite_false, simulateQ_map, StateT.run_map, prEvent_map]
            simp
        | none =>
            simp only [ite_true]
            refine ih (t + 1) (by omega) _ (fun s hs hsb => ?_)
            have hne : inputs s ≠ inputs t := fun hcon => by
              have hst := hinj s t hsb (by omega) hcon
              omega
            exact (QueryCache.cacheQuery_of_ne cache u hne).trans
              (hfresh s (Nat.le_of_succ_le hs) hsb)
      refine le_trans (tsum_le_tsum (fun u => mul_le_mul_right (hterm u) _)) ?_
      rw [tsum_fintype, Finset.sum_congr rfl (fun u _ => by rw [mul_ite, mul_zero]),
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        pow_succ', failMass, div_eq_mul_inv, ← mul_assoc]

end FORS.Completeness
end

@[expose] public section

/-!
## The counter search

`otsSign` is the search of `GraphView/Position.lean` run over the encoding inputs: the counter rides in the
hashed bytes, so the inputs below the wrap are distinct, and the trial budget is exactly the wrap.
What remains to bound its failure is the share of answers the target-sum code rejects.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Completeness

variable [Params]

open Concrete Seeded

/-- The input the counter search hashes at counter `c`, `BE_32(c)` after the message. -/
def encodeInput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (c : Nat) : HashInput :=
  tweakableHashInput parameter (.encoding lay tree leaf)
    (message ++ bytesBE 4 (BitVec.ofNat counterBits c))

/-- Counter bytes below the wrap are distinct. -/
theorem counter_bytesBE_inj {c c' : Nat} (hc : c < 2 ^ 32) (hc' : c' < 2 ^ 32)
    (h : (bytesBE 4 (BitVec.ofNat counterBits c) : HashInput)
        = bytesBE 4 (BitVec.ofNat counterBits c')) : c = c' :=
  ofNat_inj_of_lt hc hc' (bytesBE_injective h)

theorem encodeInput_inj (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (message : HashInput) {c c' : Nat}
    (hc : c < 2 ^ 32) (hc' : c' < 2 ^ 32)
    (h : encodeInput parameter lay tree leaf message c
      = encodeInput parameter lay tree leaf message c') : c = c' := by
  simp only [encodeInput, tweakableHashInput, List.append_assoc] at h
  have hpayload := List.append_cancel_left h
  have hpayload' := List.append_cancel_left hpayload
  exact counter_bytesBE_inj hc hc' (List.append_cancel_left hpayload')

end FORS.Completeness
end

/-! ## Uniform -/
@[expose] public section

/-! Uniform bit extraction. -/
namespace FORS

variable [Params]
open OracleComp OracleSpec ENNReal
theorem hashOutput_eq_of_extract {width : Nat} (hwidth : width ≤ hashOutputBits) {x y : HashOutput}
    (hlow : x.extractLsb' 0 width = y.extractLsb' 0 width)
    (hhigh : x.extractLsb' width (hashOutputBits - width)
      = y.extractLsb' width (hashOutputBits - width)) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < width
  · have := congrArg (fun b : BitVec width => b.getLsbD i) hlow
    simpa [BitVec.getLsbD_extractLsb', hlt] using this
  · have hshift : i - width < hashOutputBits - width := by omega
    have := congrArg (fun b : BitVec (hashOutputBits - width) => b.getLsbD (i - width)) hhigh
    simp only [BitVec.getLsbD_extractLsb', hshift, decide_true, Bool.true_and] at this
    rwa [show width + (i - width) = i by omega] at this

def splitHashOutput (width : Nat) (output : HashOutput) :
    BitVec width × BitVec (hashOutputBits - width) :=
  (output.extractLsb' 0 width,
    output.extractLsb' width (hashOutputBits - width))

theorem splitHashOutput_injective {width : Nat} (hwidth : width ≤ hashOutputBits) :
    Function.Injective (splitHashOutput width) := by
  intro left right heq
  apply hashOutput_eq_of_extract hwidth
  · exact congrArg Prod.fst heq
  · exact congrArg Prod.snd heq

theorem splitHashOutput_bijective {width : Nat} (hwidth : width ≤ hashOutputBits) :
    Function.Bijective (splitHashOutput width) := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨splitHashOutput_injective hwidth, ?_⟩
  rw [Fintype.card_prod, Fintype.card_bitVec, Fintype.card_bitVec, Fintype.card_bitVec, ← pow_add]
  congr
  omega

noncomputable def splitHashOutputEquiv (width : Nat) (hwidth : width ≤ hashOutputBits) :
    HashOutput ≃ BitVec width × BitVec (hashOutputBits - width) :=
  Equiv.ofBijective (splitHashOutput width) (splitHashOutput_bijective hwidth)

theorem evalDist_hashOutput_extract_uniform {width : Nat} (hwidth : width ≤ hashOutputBits) :
    ((fun output : HashOutput => output.extractLsb' 0 width) <$>
        ($ᵗ HashOutput : ProbComp HashOutput)) =ᵈ ($ᵗ BitVec width : ProbComp (BitVec width)) := by
  let split := splitHashOutput width
  have hmap :
      (fun output : HashOutput => output.extractLsb' 0 width) <$>
          ($ᵗ HashOutput : ProbComp HashOutput) =
        Prod.fst <$> (split <$> ($ᵗ HashOutput : ProbComp HashOutput)) := by
    simp [Functor.map_map, split, splitHashOutput]
  rw [hmap]
  have hsplit :
      (split <$> ($ᵗ HashOutput : ProbComp HashOutput)) =ᵈ ($ᵗ (BitVec width × BitVec (hashOutputBits - width)) :
          ProbComp (BitVec width × BitVec (hashOutputBits - width))) :=
    SampleableType.map_uniformSample_evalDistEq_of_bijective
      (α := HashOutput) (β := BitVec width × BitVec (hashOutputBits - width))
      (splitHashOutput_bijective hwidth)
  refine (hsplit.map Prod.fst).trans (EvalDistEq.of_forall_prEvent_eq fun p => ?_)
  rw [prEvent_map]
  exact SampleableType.prEvent_uniformSample_fst p

theorem evalDist_truncateHash_uniform :
    (truncateHash <$> ($ᵗ HashOutput : ProbComp HashOutput)) =ᵈ ($ᵗ Digest : ProbComp Digest) := by
  exact evalDist_hashOutput_extract_uniform (width := digestBits) (by decide)

theorem probEvent_uniform_truncateHash_mem (targets : Finset Digest) :
    Pr{let output ← ($ᵗ HashOutput : ProbComp HashOutput)}[truncateHash output ∈ targets] =
      (targets.card : ℝ≥0∞) / (Fintype.card Digest : ℝ≥0∞) := by
  have h := evalDist_truncateHash_uniform.prEvent_eq (· ∈ targets)
  rw [prEvent_map] at h
  rw [h, SampleableType.prEvent_uniformSample]
  rw [Finset.filter_univ_mem]

end FORS
end

/-! ## Digest view -/
@[expose] public section

/-!
The full view of a message digest (its index and the leaf index of each of the `k` FORS trees) is a
bijection, so a uniform digest gives a uniform view; and uniform digest calls give a uniform digest,
since FIPS 205's Algorithm 19 reads each digest bit from a distinct bit of the calls. Coverage of a
view by disclosed secrets: the selected leaf of every tree is disclosed.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Concrete

variable [Params]

abbrev FullDigestView := Index × (FTree → FLeaf)

def fullDigestView (digest : MessageDigest) : FullDigestView :=
  (digestIndex digest, digestLeaves digest)

/-- Two digests with the same bits in a window agree at every position of the window. -/
theorem getLsbD_of_extract {left right : MessageDigest} {offset len position : Nat}
    (h : left.extractLsb' offset len = right.extractLsb' offset len)
    (hlow : offset ≤ position) (hhigh : position < offset + len) :
    left.getLsbD position = right.getLsbD position := by
  have hwithin : position - offset < len := by omega
  have hbit := congrArg (fun bits : BitVec len => bits.getLsbD (position - offset)) h
  simp only [BitVec.getLsbD_extractLsb', hwithin, decide_true, Bool.true_and] at hbit
  rwa [show offset + (position - offset) = position by omega] at hbit

/-- The index and the `k` leaf indices hold every bit of the digest: bits `0 .. h - 1` are the index,
and bits `h + a κ .. h + a κ + a - 1` the leaf of tree `κ`. -/
theorem fullDigestView_injective : Function.Injective fullDigestView := by
  intro left right heq
  have hidx : left.extractLsb' 0 totalHeight = right.extractLsb' 0 totalHeight := by
    have hcomponent := congrArg (fun view : FullDigestView => BitVec.ofFin view.1) heq
    simpa only [fullDigestView, digestIndex, BitVec.ofFin_toFin] using hcomponent
  have hleaf : ∀ κ : FTree,
      left.extractLsb' (leafOffset κ) forsHeight = right.extractLsb' (leafOffset κ) forsHeight := by
    intro κ
    have hcomponent := congrArg (fun view : FullDigestView => BitVec.ofFin (view.2 κ)) heq
    simpa only [fullDigestView, digestLeaves, BitVec.ofFin_toFin] using hcomponent
  apply BitVec.eq_of_getLsbD_eq
  intro position hposition
  by_cases hlow : position < totalHeight
  · exact getLsbD_of_extract hidx (Nat.zero_le _) (by omega)
  · have ha := forsHeight_pos
    have hk : (position - totalHeight) / forsHeight < forsTrees := by
      have : position - totalHeight < forsTrees * forsHeight := by
        unfold messageDigestBits at hposition; omega
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
    let κ : FTree := ⟨(position - totalHeight) / forsHeight, hk⟩
    refine getLsbD_of_extract (hleaf κ) ?_ ?_
    · have := Nat.div_mul_le_self (position - totalHeight) forsHeight
      simp only [leafOffset, κ]
      rw [mul_comm]
      omega
    · have := Nat.lt_div_mul_add (a := position - totalHeight) ha
      simp only [leafOffset, κ]
      rw [mul_comm]
      omega

theorem fullDigestView_bijective : Function.Bijective fullDigestView := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨fullDigestView_injective, ?_⟩
  rw [Fintype.card_bitVec, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  unfold messageDigestBits
  ring

theorem evalDist_fullDigestView_uniform :
    (fullDigestView <$> ($ᵗ MessageDigest : ProbComp MessageDigest)) =ᵈ ($ᵗ FullDigestView : ProbComp FullDigestView) :=
  SampleableType.map_uniformSample_evalDistEq_of_bijective (α := MessageDigest) (β := FullDigestView)
    fullDigestView_bijective

/-! ### Reading the digest bit by bit

Bit `g` of the calls is bit `g % 256` of call `g / 256`, so byte `j` of `digestOutputBytes` holds bits
`8 j .. 8 j + 7`. Every bit of the digest is one bit of the calls (`digestSource`), and distinct bits of
the digest come from distinct bits of the calls (`digestTarget` inverts it). -/

/-- Bit `g` of the digest calls, call 0 in the low 256 bits. -/
def outputBit (outputs : DigestCall → HashOutput) (g : Nat) : Bool :=
  if h : g / 256 < digestCalls then (outputs ⟨g / 256, h⟩).getLsbD (g % 256) else false

theorem digestOutputBytes_eq (outputs : DigestCall → HashOutput) :
    digestOutputBytes outputs = List.ofFn (fun j : Fin (digestCalls * 32) =>
      UInt8.ofBitVec ((outputs ⟨j.val / 32, by have := j.isLt; omega⟩).extractLsb' (8 * (j.val % 32)) 8)) := by
  rw [List.ofFn_mul, digestOutputBytes]
  congr 1
  congr 1
  funext call
  unfold bytesLE
  congr 1
  funext i
  have h1 : (call.val * 32 + i.val) / 32 = call.val := by omega
  have h2 : (call.val * 32 + i.val) % 32 = i.val := by omega
  simp only [h1, h2, Fin.eta]
  rfl

theorem digestOutputBytes_length (outputs : DigestCall → HashOutput) :
    (digestOutputBytes outputs).length = digestCalls * 32 := by
  rw [digestOutputBytes_eq, List.length_ofFn]

theorem testBit_digestOutputByte (outputs : DigestCall → HashOutput) (j t : Nat) (ht : t < 8) :
    ((digestOutputBytes outputs).getD j 0).toNat.testBit t = outputBit outputs (8 * j + t) := by
  rw [digestOutputBytes_eq, List.getD_eq_getElem?_getD, List.getElem?_ofFn, outputBit]
  by_cases hj : j < digestCalls * 32
  · have hc : (8 * j + t) / 256 < digestCalls := by omega
    rw [dite_eq_left hj, dite_eq_left hc]
    have h1 : (8 * j + t) / 256 = j / 32 := by omega
    have h2 : (8 * j + t) % 256 = 8 * (j % 32) + t := by omega
    simp only [Option.getD_some, UInt8.toNat_ofBitVec, BitVec.testBit_toNat, BitVec.getLsbD_extractLsb', ht,
      decide_true, Bool.true_and, h1, h2]
  · have hc : ¬ (8 * j + t) / 256 < digestCalls := by omega
    rw [dite_eq_right hj, dite_eq_right hc]
    simp

/-- The bit of a byte string read least significant bit first that holds bit `p` of the string read most
significant bit first. -/
def msbPos (p : Nat) : Nat := 8 * (p / 8) + (7 - p % 8)

theorem msbBit_digestOutputBytes (outputs : DigestCall → HashOutput) (p : Nat) :
    msbBit (digestOutputBytes outputs) p = (outputBit outputs (msbPos p)).toNat := by
  rw [msbBit, ← Nat.toNat_testBit, testBit_digestOutputByte _ _ _ (by omega), msbPos]

theorem msbBit_lt (bytes : List UInt8) (p : Nat) : msbBit bytes p < 2 := Nat.mod_lt _ (by decide)

theorem msbField_succ (bytes : List UInt8) (offset width : Nat) :
    msbField bytes offset (width + 1) = 2 * msbField bytes offset width + msbBit bytes (offset + width) := by
  simp only [msbField, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem msbField_lt (bytes : List UInt8) (offset : Nat) : ∀ width, msbField bytes offset width < 2 ^ width
  | 0 => by simp [msbField]
  | width + 1 => by
    have := msbField_lt bytes offset width
    have := msbBit_lt bytes (offset + width)
    rw [msbField_succ, pow_succ]
    omega

/-- Bit `i` of a `base_2b` value is the string's bit `width - 1 - i` places after its offset. -/
theorem testBit_msbField (bytes : List UInt8) (offset : Nat) : ∀ width i : Nat,
    (msbField bytes offset width).testBit i =
      (decide (i < width) && decide (msbBit bytes (offset + (width - 1 - i)) = 1))
  | 0, i => by simp [msbField]
  | width + 1, 0 => by
      have hlt := msbBit_lt bytes (offset + width)
      have hmod : (2 * msbField bytes offset width + msbBit bytes (offset + width)) % 2 =
          msbBit bytes (offset + width) := by omega
      rw [msbField_succ, Nat.testBit_zero, hmod]
      simp
  | width + 1, i + 1 => by
      have hlt := msbBit_lt bytes (offset + width)
      have hdiv : (2 * msbField bytes offset width + msbBit bytes (offset + width)) / 2 =
          msbField bytes offset width := by omega
      rw [msbField_succ, Nat.testBit_succ, hdiv, testBit_msbField bytes offset width i]
      have hidx : width + 1 - 1 - (i + 1) = width - 1 - i := by omega
      rw [hidx]
      simp

theorem beInt_append (l : List UInt8) (x : UInt8) : beInt (l ++ [x]) = 2 ^ 8 * beInt l + x.toNat := by
  simp [beInt, List.foldl_append]

/-- Bit `i` of a big-endian integer is bit `i % 8` of its byte `i / 8` from the end. -/
theorem testBit_beInt (l : List UInt8) : ∀ i : Nat, (beInt l).testBit i =
    (decide (i < 8 * l.length) && (l.getD (l.length - 1 - i / 8) 0).toNat.testBit (i % 8)) := by
  induction l using List.reverseRecOn with
  | nil => intro i; simp [beInt]
  | append_singleton l x ih =>
    intro i
    rw [beInt_append, Nat.testBit_two_pow_mul_add _ x.toNat_lt, List.length_append, List.length_singleton]
    split_ifs with hi
    · have h0 : l.length + 1 - 1 - i / 8 = l.length := by omega
      have hx : (l ++ [x]).getD l.length 0 = x := by simp [List.getD_eq_getElem?_getD]
      have : i < 8 * (l.length + 1) := by omega
      rw [h0, hx, Nat.mod_eq_of_lt hi]
      simp [this]
    · rw [ih]
      by_cases hlt : i - 8 < 8 * l.length
      · have hi' : i < 8 * (l.length + 1) := by omega
        have h0 : l.length + 1 - 1 - i / 8 = l.length - 1 - (i - 8) / 8 := by omega
        have h1 : (i - 8) % 8 = i % 8 := by omega
        have hx : (l ++ [x]).getD (l.length - 1 - (i - 8) / 8) 0 = l.getD (l.length - 1 - (i - 8) / 8) 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show l.length - 1 - (i - 8) / 8 < l.length by omega)]
        rw [h0, h1, hx]
        simp [hlt, hi']
      · have hi' : ¬ i < 8 * (l.length + 1) := by omega
        simp [hlt, hi']

theorem getD_take_drop (bytes : List UInt8) (s t j : Nat) (hj : j < t) :
    ((bytes.drop s).take t).getD j 0 = bytes.getD (s + j) 0 := by
  simp [List.getD_eq_getElem?_getD, hj, List.getElem?_drop]

theorem length_take_drop (bytes : List UInt8) (s t : Nat) (h : s + t ≤ bytes.length) :
    ((bytes.drop s).take t).length = t := by
  simp only [List.length_take, List.length_drop]
  omega

/-- `k` values of `a` bits packed least significant first stay below `2^(a k)`. -/
theorem packed_lt (a : Nat) : ∀ {k : Nat} (f : Fin k → Nat), (∀ κ, f κ < 2 ^ a) →
    ∑ κ : Fin k, f κ * 2 ^ (a * κ.val) < 2 ^ (a * k)
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Fin.sum_univ_castSucc]
    have ih := packed_lt a (fun κ : Fin k => f κ.castSucc) (fun κ => hf _)
    have hl : (f (Fin.last k) + 1) * 2 ^ (a * k) ≤ 2 ^ a * 2 ^ (a * k) :=
      Nat.mul_le_mul_right _ (hf (Fin.last k))
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [show a * (k + 1) = a + a * k by ring, pow_add]
    rw [Nat.add_mul, Nat.one_mul] at hl
    omega

/-- Bit `i` of `k` packed values of `a` bits is bit `i % a` of value `i / a`. -/
theorem testBit_packed (a : Nat) (ha : 0 < a) : ∀ {k : Nat} (f : Fin k → Nat), (∀ κ, f κ < 2 ^ a) →
    ∀ i : Nat, (∑ κ : Fin k, f κ * 2 ^ (a * κ.val)).testBit i =
      if hi : i / a < k then (f ⟨i / a, hi⟩).testBit (i % a) else false
  | 0, _, _, i => by simp
  | k + 1, f, hf, i => by
    rw [Fin.sum_univ_castSucc]
    have hlow := packed_lt a (fun κ : Fin k => f κ.castSucc) (fun κ => hf _)
    have ih := testBit_packed a ha (fun κ : Fin k => f κ.castSucc) (fun κ => hf _) i
    simp only [Fin.val_castSucc, Fin.val_last] at hlow ih ⊢
    rw [add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ hlow]
    have hdm := Nat.div_add_mod i a
    split_ifs with h1 h2 h2
    · have h3 : i / a < k := (Nat.div_lt_iff_lt_mul ha).2 (by rw [mul_comm]; exact h1)
      rw [ih, dite_eq_left h3]
      rfl
    · exact absurd (Nat.lt_succ_of_lt ((Nat.div_lt_iff_lt_mul ha).2 (by rw [mul_comm]; exact h1))) h2
    · have h3 : i / a = k := by
        apply Nat.div_eq_of_lt_le
        · rw [mul_comm]; omega
        · have := (Nat.div_lt_iff_lt_mul ha).1 h2
          rw [Nat.succ_mul]; rw [Nat.add_mul, one_mul] at this; omega
      have h4 : i % a = i - a * k := by rw [h3] at hdm; omega
      have h5 : (⟨i / a, h2⟩ : Fin (k + 1)) = Fin.last k := Fin.ext h3
      rw [h5, h4]
    · have h3 : (k + 1) * a ≤ i := (Nat.le_div_iff_mul_le ha).1 (by omega)
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (hf _) (Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul, one_mul, mul_comm k a] at h3; omega))

theorem digestIndexValue_lt (bytes : List UInt8) : digestIndexValue bytes < 2 ^ totalHeight := by
  have hb := bottomHeight_le
  unfold digestIndexValue
  have h1 := Nat.mod_lt (beInt ((bytes.drop mdBytes).take treeIndexBytes)) (Nat.two_pow_pos (totalHeight - bottomHeight))
  have h2 := Nat.mod_lt (beInt ((bytes.drop (mdBytes + treeIndexBytes)).take leafIndexBytes)) (Nat.two_pow_pos bottomHeight)
  have h3 : (beInt ((bytes.drop mdBytes).take treeIndexBytes) % 2 ^ (totalHeight - bottomHeight) + 1) * 2 ^ bottomHeight ≤
      2 ^ (totalHeight - bottomHeight) * 2 ^ bottomHeight := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel hb, Nat.add_mul, one_mul] at h3
  omega

theorem testBit_digestIndexValue (bytes : List UInt8) (q : Nat) : (digestIndexValue bytes).testBit q =
    if q < bottomHeight then (beInt ((bytes.drop (mdBytes + treeIndexBytes)).take leafIndexBytes)).testBit q
    else (decide (q - bottomHeight < totalHeight - bottomHeight) &&
      (beInt ((bytes.drop mdBytes).take treeIndexBytes)).testBit (q - bottomHeight)) := by
  unfold digestIndexValue
  rw [mul_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow]
  split_ifs with h <;> simp [h]

theorem testBit_digestFieldsValue (bytes : List UInt8) (q : Nat) : (digestFieldsValue bytes).testBit q =
    if q < totalHeight then (digestIndexValue bytes).testBit q
    else if _ : (q - totalHeight) / forsHeight < forsTrees then
      (msbField bytes (forsHeight * ((q - totalHeight) / forsHeight)) forsHeight).testBit
        ((q - totalHeight) % forsHeight)
    else false := by
  have hsum : ∑ κ : FTree, msbField bytes (forsHeight * κ.val) forsHeight * 2 ^ (totalHeight + forsHeight * κ.val) =
      2 ^ totalHeight * ∑ κ : FTree, msbField bytes (forsHeight * κ.val) forsHeight * 2 ^ (forsHeight * κ.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [pow_add]
    ring
  have hfield : ∀ κ : FTree, msbField bytes (forsHeight * κ.val) forsHeight < 2 ^ forsHeight := fun κ =>
    msbField_lt bytes _ forsHeight
  have hp := testBit_packed forsHeight forsHeight_pos
    (fun κ : FTree => msbField bytes (forsHeight * κ.val) forsHeight) hfield (q - totalHeight)
  rw [digestFieldsValue, hsum, add_comm, Nat.testBit_two_pow_mul_add _ (digestIndexValue_lt bytes)]
  by_cases h : q < totalHeight
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    exact hp

/-- The FORS leaf bits, `base_2b` reads them: digest bit `q ≥ h` is bit `forsBit q` of the string read most
significant bit first. -/
def forsBit (q : Nat) : Nat :=
  forsHeight * ((q - totalHeight) / forsHeight) + (forsHeight - 1 - (q - totalHeight) % forsHeight)

/-- The digest bit that bit `p` of the leaf string, read most significant bit first, lands at. -/
def forsTarget (p : Nat) : Nat :=
  totalHeight + forsHeight * (p / forsHeight) + (forsHeight - 1 - p % forsHeight)

theorem forsBit_lt {q : Nat} (hlow : totalHeight ≤ q) (hq : q < messageDigestBits) :
    forsBit q < forsTrees * forsHeight := by
  have ha := forsHeight_pos
  unfold messageDigestBits at hq
  have hr := Nat.mod_lt (q - totalHeight) ha
  have hκ : (q - totalHeight) / forsHeight < forsTrees := (Nat.div_lt_iff_lt_mul ha).2 (by omega)
  have hle := Nat.mul_le_mul_left forsHeight (Nat.succ_le_of_lt hκ)
  rw [Nat.mul_succ, mul_comm forsHeight forsTrees] at hle
  unfold forsBit
  omega

theorem forsTarget_forsBit {q : Nat} (hlow : totalHeight ≤ q) : forsTarget (forsBit q) = q := by
  have ha := forsHeight_pos
  have hdm := Nat.div_add_mod (q - totalHeight) forsHeight
  have hr := Nat.mod_lt (q - totalHeight) ha
  have hs : forsHeight - 1 - (q - totalHeight) % forsHeight < forsHeight := by omega
  unfold forsTarget forsBit
  rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  omega

theorem msbPos_msbPos (p : Nat) : msbPos (msbPos p) = p := by unfold msbPos; omega

/-- The bit of the calls that digest bit `q` is read from. -/
def digestSource (q : Nat) : Nat :=
  if q < bottomHeight then 8 * (mdBytes + treeIndexBytes + leafIndexBytes - 1 - q / 8) + q % 8
  else if q < totalHeight then
    8 * (mdBytes + treeIndexBytes - 1 - (q - bottomHeight) / 8) + (q - bottomHeight) % 8
  else msbPos (forsBit q)

/-- The digest bit read from bit `g` of the calls. -/
def digestTarget (g : Nat) : Nat :=
  if g / 8 < mdBytes then forsTarget (msbPos g)
  else if g / 8 < mdBytes + treeIndexBytes then bottomHeight + 8 * (mdBytes + treeIndexBytes - 1 - g / 8) + g % 8
  else 8 * (mdBytes + treeIndexBytes + leafIndexBytes - 1 - g / 8) + g % 8

theorem field_bytes_le : bottomHeight ≤ 8 * leafIndexBytes ∧ totalHeight - bottomHeight ≤ 8 * treeIndexBytes ∧
    forsTrees * forsHeight ≤ 8 * mdBytes ∧ mdBytes + treeIndexBytes + leafIndexBytes ≤ digestCalls * 32 := by
  unfold digestCalls digestBytes leafIndexBytes treeIndexBytes mdBytes
  omega

theorem digestTarget_source {q : Nat} (hq : q < messageDigestBits) : digestTarget (digestSource q) = q := by
  have hb := bottomHeight_le
  obtain ⟨hli, hti, hmd, -⟩ := field_bytes_le
  unfold digestSource
  split_ifs with h1 h2
  · unfold digestTarget
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · unfold digestTarget
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    omega
  · have hp := forsBit_lt (by omega) hq
    unfold digestTarget
    rw [ite_eq_left (by unfold msbPos; omega), msbPos_msbPos, forsTarget_forsBit (by omega)]

theorem digestSource_lt {q : Nat} (hq : q < messageDigestBits) : digestSource q < hashOutputBits * digestCalls := by
  have hb := bottomHeight_le
  obtain ⟨hli, hti, hmd, hN⟩ := field_bytes_le
  unfold digestSource hashOutputBits
  split_ifs with h1 h2
  · omega
  · omega
  · have hp := forsBit_lt (by omega) hq
    unfold msbPos
    omega

/-- Every bit of the digest is one bit of the calls. -/
theorem getLsbD_truncateMessageDigest (outputs : DigestCall → HashOutput) {q : Nat} (hq : q < messageDigestBits) :
    (truncateMessageDigest outputs).getLsbD q = outputBit outputs (digestSource q) := by
  have hb := bottomHeight_le
  obtain ⟨hli, hti, hmd, hN⟩ := field_bytes_le
  have hlen := digestOutputBytes_length outputs
  rw [truncateMessageDigest, BitVec.getLsbD_ofNat, decide_eq_true hq, Bool.true_and, testBit_digestFieldsValue]
  by_cases hbq : q < bottomHeight
  · have hh : q < totalHeight := by omega
    rw [ite_eq_left hh, testBit_digestIndexValue, ite_eq_left hbq, digestSource, ite_eq_left hbq, testBit_beInt,
      length_take_drop _ _ _ (by omega), getD_take_drop _ _ _ _ (by omega),
      testBit_digestOutputByte _ _ _ (by omega), decide_eq_true (by omega), Bool.true_and]
    congr 2
    omega
  · by_cases hh : q < totalHeight
    · rw [ite_eq_left hh, testBit_digestIndexValue, ite_eq_right hbq, digestSource, ite_eq_right hbq, ite_eq_left hh, testBit_beInt,
        length_take_drop _ _ _ (by omega), getD_take_drop _ _ _ _ (by omega),
        testBit_digestOutputByte _ _ _ (by omega), decide_eq_true (by omega), decide_eq_true (by omega),
        Bool.true_and, Bool.true_and]
      congr 2
      omega
    · have hk : (q - totalHeight) / forsHeight < forsTrees := by
        unfold messageDigestBits at hq
        exact (Nat.div_lt_iff_lt_mul forsHeight_pos).2 (by omega)
      rw [ite_eq_right hh, dite_eq_left hk, digestSource, ite_eq_right hbq, ite_eq_right hh, testBit_msbField,
        decide_eq_true (Nat.mod_lt _ forsHeight_pos), Bool.true_and, msbBit_digestOutputBytes]
      unfold forsBit
      cases outputBit outputs _ <;> rfl

theorem sourceFin_injective :
    Function.Injective fun q : Fin messageDigestBits =>
      (⟨digestSource q.val, digestSource_lt q.isLt⟩ : Fin (hashOutputBits * digestCalls)) := by
  intro x y h
  have := congrArg (fun g : Fin (hashOutputBits * digestCalls) => digestTarget g.val) h
  simp only [digestTarget_source x.isLt, digestTarget_source y.isLt] at this
  exact Fin.ext this

/-- The bits of the calls that the digest drops. -/
abbrev DroppedBit := {g : Fin (hashOutputBits * digestCalls) //
  g ∈ (Finset.univ.image fun q : Fin messageDigestBits =>
    (⟨digestSource q.val, digestSource_lt q.isLt⟩ : Fin (hashOutputBits * digestCalls)))ᶜ}

/-- The digest calls, as the digest and the bits it drops. -/
def splitCalls (outputs : DigestCall → HashOutput) : MessageDigest × (DroppedBit → Bool) :=
  (truncateMessageDigest outputs, fun g => outputBit outputs g.val.val)

theorem outputs_ext {left right : DigestCall → HashOutput}
    (h : ∀ g < hashOutputBits * digestCalls, outputBit left g = outputBit right g) : left = right := by
  funext call
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := call.isLt
  unfold hashOutputBits at hi h
  have hbit := h (256 * call.val + i) (by omega)
  have h1 : (256 * call.val + i) / 256 = call.val := by omega
  have h2 : (256 * call.val + i) % 256 = i := by omega
  unfold outputBit at hbit
  rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hbit
  simpa only [h1, h2, Fin.eta] using hbit

theorem splitCalls_bijective : Function.Bijective splitCalls := by
  apply (Fintype.bijective_iff_injective_and_card _).2
  refine ⟨fun left right heq => outputs_ext fun g hg => ?_, ?_⟩
  · by_cases hmem : (⟨g, hg⟩ : Fin (hashOutputBits * digestCalls)) ∈ (Finset.univ.image fun q : Fin messageDigestBits =>
        (⟨digestSource q.val, digestSource_lt q.isLt⟩ : Fin (hashOutputBits * digestCalls)))
    · obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hmem
      have hg' : digestSource q.val = g := congrArg Fin.val hq
      have hd := congrArg (fun x => (Prod.fst x).getLsbD q.val) heq
      simp only [splitCalls, getLsbD_truncateMessageDigest _ q.isLt, hg'] at hd
      exact hd
    · have hd := congrFun (congrArg Prod.snd heq) ⟨⟨g, hg⟩, Finset.mem_compl.2 hmem⟩
      exact hd
  · have hd : Fintype.card DroppedBit = hashOutputBits * digestCalls - messageDigestBits := by
      rw [Fintype.card_coe, Finset.card_compl, Finset.card_image_of_injective _ sourceFin_injective,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hd, Fintype.card_bitVec,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' messageDigestBits_le, mul_comm]

/-- Uniform outputs of the digest calls give a uniform digest. -/
theorem evalDist_truncateMessageDigest_uniform :
    (truncateMessageDigest <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))) =ᵈ
      ($ᵗ MessageDigest : ProbComp MessageDigest) := by
  have hmap : truncateMessageDigest <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput)) =
      Prod.fst <$> (splitCalls <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))) := by
    simp [Functor.map_map, splitCalls]
  rw [hmap]
  refine ((SampleableType.map_uniformSample_evalDistEq_of_bijective (α := DigestCall → HashOutput)
    (β := MessageDigest × (DroppedBit → Bool)) splitCalls_bijective).map Prod.fst).trans ?_
  exact EvalDistEq.of_forall_prEvent_eq fun p => by
    simpa only [prEvent_map] using SampleableType.prEvent_uniformSample_fst
      (β := DroppedBit → Bool) p

/-! ### Coverage -/

/-- The revealed secrets of every FORS tree, by leaf. -/
abbrev Disclosures := Index → FTree → Finset FLeaf

/-- The leaf the view selects in tree `κ` is disclosed. -/
def TreeCov (revealed : Disclosures) (view : FullDigestView) (κ : FTree) : Prop :=
  view.2 κ ∈ revealed view.1 κ

instance (revealed : Disclosures) (view : FullDigestView) : DecidablePred (TreeCov revealed view) :=
  fun κ => by unfold TreeCov; infer_instance

/-- The leaf the view selects in every tree is disclosed. -/
def Covered (revealed : Disclosures) (view : FullDigestView) : Prop :=
  ∀ κ : FTree, TreeCov revealed view κ

instance (revealed : Disclosures) : DecidablePred (Covered revealed) := fun view => by
  unfold Covered; infer_instance

end FORS.Concrete
end

@[expose] public section

/-!
## What one encoding trial rejects

A trial keeps the low `144` bits of a uniform answer, and that truncation is uniform on digests
(`probEvent_uniform_truncateHash_mem`). So one trial accepts exactly as often as a uniform digest
decodes, which by `Scheme/RandomOracle.lean` is at least `2 ^ 130` times in `2 ^ 144`.
-/

open Finset ENNReal OracleComp OracleSpec

namespace FORS.Completeness

variable [Params]

open TargetSum

/-- The accepted share is the code's size over the digest space. -/
theorem probEvent_accept :
    Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[(decodeDigest (truncateHash u)).isSome]
      = ((univ.filter fun d : Digest => (decodeDigest d).isSome).card : ℝ≥0∞)
          / (Fintype.card Digest : ℝ≥0∞) := by
  rw [← FORS.probEvent_uniform_truncateHash_mem
    (univ.filter fun d : Digest => (decodeDigest d).isSome)]
  exact prEvent_congr _ _ _ fun u => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- One trial rejects at most `1 - 2 ^ -14` of the answers. -/
theorem failMass_encoding_add_le :
    failMass (fun out => decodeDigest (truncateHash out)) + ((2 : ℝ≥0∞) ^ 14)⁻¹ ≤ 1 := by
  obtain ⟨accepted, haccepted⟩ :
      ∃ n, (univ.filter fun d : Digest => (decodeDigest d).isSome).card = n := ⟨_, rfl⟩
  have hnat : (2 : Nat) ^ 130 ≤ accepted := haccepted ▸ two_pow_le_card_accepting
  have hcard : (Fintype.card Digest : ℝ≥0∞) = (2 : ℝ≥0∞) ^ 144 := by
    rw [show Fintype.card Digest = 2 ^ 144 by simp [digestBits], Nat.cast_pow, Nat.cast_ofNat]
  have hcompl : Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[(decodeDigest (truncateHash u)).isSome]
      + Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[¬ (decodeDigest (truncateHash u)).isSome = true]
      = 1 := by
    rw [OracleComp.prEvent_not_eq_one_sub]
    exact add_tsub_cancel_of_le (prEvent_le_one _)
  have hreject : Pr{let u ← ($ᵗ HashOutput : ProbComp HashOutput)}[¬ (decodeDigest (truncateHash u)).isSome = true]
      = failMass (fun out => decodeDigest (truncateHash out)) := by
    rw [failMass_eq_probEvent]
    exact prEvent_congr _ _ _ fun u => by cases decodeDigest (truncateHash u) <;> simp
  rw [hreject, probEvent_accept, hcard, haccepted] at hcompl
  have hshare : ((2 : ℝ≥0∞) ^ 14)⁻¹ ≤ (accepted : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 144 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp)),
      show (2 : ℝ≥0∞) ^ 144 = 2 ^ 14 * 2 ^ 130 by rw [← pow_add],
      ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    exact_mod_cast hnat
  exact (add_le_add le_rfl hshare).trans_eq ((add_comm _ _).trans hcompl)

end FORS.Completeness
end

/-! ## Domains -/
@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Injectivity and separation of the candidate's exact byte inputs. These facts keep the
derivation and verification addresses distinct in later random-oracle reductions. -/

namespace FORS.Security

variable [Params]

/-- The fixed-width prefix `PK.seed || ADRS` determines its fields and parameter, with no restriction
on payload. -/
theorem fieldInput_injective {fields fields' : Adrs}
    {parameter parameter' : PublicParameter} {payload payload' : HashInput}
    (h : bytesLE 18 parameter ++ adrsBytes fields ++ payload =
      bytesLE 18 parameter' ++ adrsBytes fields' ++ payload') :
    fields = fields' ∧ parameter = parameter' ∧ payload = payload' := by
  obtain ⟨hprefix, hpayload⟩ := List.append_inj h (by simp [adrsBytes_length, bytesLE_length])
  obtain ⟨hparameter, hfields⟩ := List.append_inj hprefix (by simp [bytesLE_length])
  exact ⟨adrsBytes_injective hfields, bytesLE_injective hparameter, hpayload⟩

end FORS.Security

namespace FORS.Completeness

variable [Params]

/-- Domain separation is independent of the public parameter and payload: the type is byte 27 of
every addressed input. -/
theorem fieldInput_ne_of_type_ne_across (parameter parameter' : PublicParameter)
    {fields1 fields2 : Adrs} (htype : fields1.type ≠ fields2.type)
    (payload1 payload2 : HashInput) :
    bytesLE 18 parameter ++ adrsBytes fields1 ++ payload1 ≠
      bytesLE 18 parameter' ++ adrsBytes fields2 ++ payload2 := fun h =>
  htype (congrArg Adrs.type (Security.fieldInput_injective h).1)

end FORS.Completeness

namespace FORS.Security

variable [Params]

theorem tweakableInput_injective {parameter parameter' : PublicParameter}
    {domain domain' : HashDomain} {payload payload' : HashInput}
    (h : tweakableHashInput parameter domain payload =
      tweakableHashInput parameter' domain' payload') :
    hashDomainFields domain = hashDomainFields domain' ∧
      parameter = parameter' ∧ payload = payload' :=
  fieldInput_injective h

/-! ### Addresses

Every field of an address is one of its words, which gives it back below the word's width
(`makeAdrs_inj`); a FORS node's word `2^s κ + j`, with `j < 2^s`, gives back `κ` and `j`
(`mul_add_inj`), and the bottom key's tree and leaf give back the index. -/

theorem two_pow_forsHeight_le : 2 ^ forsHeight ≤ 2 ^ 12 :=
  Nat.pow_le_pow_right (by decide) Params.forsHeight_le

theorem tree_lt_two_pow_28 (tree : TreeIndex) : tree.val < 2 ^ 28 :=
  lt_of_lt_of_le tree.isLt two_pow_totalHeight_le

theorem leaf_lt_two_pow_28 (leaf : LeafIndex) : leaf.val < 2 ^ 28 :=
  lt_of_lt_of_le leaf.isLt ((Nat.pow_le_pow_right (by decide) maxLayerHeight_le).trans
    two_pow_totalHeight_le)

theorem layerByte_lt_four (lay : Layer) : layerByte lay < 4 := by
  have := numLayers_le
  unfold layerByte
  omega

/-- The fields `makeAdrs` packs, each below its width, are its arguments. -/
theorem makeAdrs_inj {l t y k w v l' t' y' k' w' v' : Nat} (hl : l < 2 ^ 8) (hl' : l' < 2 ^ 8)
    (ht : t < 2 ^ 64) (ht' : t' < 2 ^ 64) (hy : y < 2 ^ 8) (hy' : y' < 2 ^ 8) (hk : k < 2 ^ 32)
    (hk' : k' < 2 ^ 32) (hw : w < 2 ^ 32) (hw' : w' < 2 ^ 32) (hv : v < 2 ^ 32) (hv' : v' < 2 ^ 32)
    (h : makeAdrs l t y k w v = makeAdrs l' t' y' k' w' v') :
    l = l' ∧ t = t' ∧ y = y' ∧ k = k' ∧ w = w' ∧ v = v' := by
  simp only [makeAdrs, Adrs.mk.injEq] at h
  exact ⟨ofNat_inj_of_lt hl hl' h.1, ofNat_inj_of_lt ht ht' h.2.1, ofNat_inj_of_lt hy hy' h.2.2.1,
    ofNat_inj_of_lt hk hk' h.2.2.2.1, ofNat_inj_of_lt hw hw' h.2.2.2.2.1,
    ofNat_inj_of_lt hv hv' h.2.2.2.2.2⟩

/-- The type of `makeAdrs`. -/
theorem makeAdrs_type (l t y k w v : Nat) :
    (makeAdrs l t y k w v).type = BitVec.ofNat 8 y := rfl

/-- `a 2^s + b` with `b < 2^s` gives back `a` and `b`. -/
theorem mul_add_inj {P a b a' b' : Nat} (hb : b < P) (hb' : b' < P) (h : a * P + b = a' * P + b') :
    a = a' ∧ b = b' := by
  have hP : 0 < P := by omega
  have hdiv : ∀ x y, y < P → (x * P + y) / P = x := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hy, Nat.zero_add]
  have hmod : ∀ x y, y < P → (x * P + y) % P = y := fun x y hy => by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  exact ⟨by rw [← hdiv a b hb, h, hdiv a' b' hb'], by rw [← hmod a b hb, h, hmod a' b' hb']⟩

/-- A FORS node's word, `κ 2^s + j` with `κ < 64`, `j < 2^s` and `s ≤ 12`, fits 32 bits. -/
theorem forsWord_lt {κ j s : Nat} (hκ : κ < 64) (hj : j < 2 ^ s) (hs : s ≤ 12) :
    κ * 2 ^ s + j < 2 ^ 32 := by
  have h1 : κ * 2 ^ s + j < (κ + 1) * 2 ^ s := by rw [Nat.succ_mul]; omega
  have h2 : (κ + 1) * 2 ^ s ≤ 64 * 2 ^ 12 :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hs)
  exact lt_of_lt_of_le h1 (h2.trans (by norm_num))

/-- A key's address determines the layer, tree and leaf, and its type and words. -/
theorem keyFields_inj {y y' : Nat} {lay lay' : Layer} {tree tree' : TreeIndex}
    {leaf leaf' : LeafIndex} {w v w' v' : Nat} (hy : y < 2 ^ 8) (hy' : y' < 2 ^ 8) (hw : w < 2 ^ 32)
    (hw' : w' < 2 ^ 32) (hv : v < 2 ^ 32) (hv' : v' < 2 ^ 32)
    (h : keyFields y lay tree leaf w v = keyFields y' lay' tree' leaf' w' v') :
    lay = lay' ∧ tree = tree' ∧ leaf = leaf' ∧ y = y' ∧ w = w' ∧ v = v' := by
  have hlb := layerByte_lt_four lay
  have hlb' := layerByte_lt_four lay'
  have htr := tree_lt_two_pow_28 tree
  have htr' := tree_lt_two_pow_28 tree'
  have hlf := leaf_lt_two_pow_28 leaf
  have hlf' := leaf_lt_two_pow_28 leaf'
  obtain ⟨hl, ht, hyy, hk, hww, hvv⟩ := makeAdrs_inj (by omega) (by omega) (by omega) (by omega)
    hy hy' (by omega) (by omega) hw hw' hv hv' h
  exact ⟨layerByte_injective hl, Fin.ext ht, Fin.ext hk, hyy, hww, hvv⟩

/-- The type of a key's address. -/
theorem keyFields_type (y : Nat) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (w v : Nat) :
    (keyFields y lay tree leaf w v).type = BitVec.ofNat 8 y := rfl

/-- A FORS instance's address determines the instance, and its type and words. -/
theorem forsFields_inj {y y' : Nat} {index index' : Index} {w v w' v' : Nat} (hy : y < 2 ^ 8)
    (hy' : y' < 2 ^ 8) (hw : w < 2 ^ 32) (hw' : w' < 2 ^ 32) (hv : v < 2 ^ 32) (hv' : v' < 2 ^ 32)
    (h : forsFields y index w v = forsFields y' index' w' v') :
    index = index' ∧ y = y' ∧ w = w' ∧ v = v' := by
  have hi := index_lt_two_pow_32 index
  have hi' := index_lt_two_pow_32 index'
  have hd : ∀ i : Index, i.val / 2 ^ bottomHeight < 2 ^ 64 := fun i =>
    (Nat.div_le_self _ _).trans_lt ((index_lt_two_pow_32 i).trans (by decide))
  have hm : ∀ i : Index, i.val % 2 ^ bottomHeight < 2 ^ 32 := fun i =>
    (Nat.mod_le _ _).trans_lt (index_lt_two_pow_32 i)
  obtain ⟨-, ht, hyy, hk, hww, hvv⟩ := makeAdrs_inj (by decide) (by decide) (hd index) (hd index')
    hy hy' (hm index) (hm index') hw hw' hv hv' h
  refine ⟨Fin.ext ?_, hyy, hww, hvv⟩
  rw [← Nat.div_add_mod index.val (2 ^ bottomHeight), ← Nat.div_add_mod index'.val (2 ^ bottomHeight),
    ht, hk]

/-- The type of a FORS instance's address. -/
theorem forsFields_type (y : Nat) (index : Index) (w v : Nat) :
    (forsFields y index w v).type = BitVec.ofNat 8 y := rfl

/-- A FORS node's address determines the instance, the tree, the height and the node. -/
theorem forsNodeFields_inj {index index' : Index} {κ κ' : FTree} {height height' node node' : Nat}
    (hh : height ≤ forsHeight) (hh' : height' ≤ forsHeight) (hn : node < 2 ^ forsHeight)
    (hn' : node' < 2 ^ forsHeight)
    (h : forsNodeFields index κ height node = forsNodeFields index' κ' height' node') :
    index = index' ∧ κ = κ' ∧ height = height' ∧ node = node' := by
  have hk := κ.isLt; have hk' := κ'.isLt; have := Params.forsTrees_le; have ha := Params.forsHeight_le
  unfold forsNodeFields at h
  split_ifs at h with hin hin'
  · obtain ⟨hi, -, hz, hw⟩ := forsFields_inj (by decide) (by decide) (by omega) (by omega)
      (forsWord_lt (by omega) hin (by omega)) (forsWord_lt (by omega) hin' (by omega)) h
    subst hz
    obtain ⟨hκ, hnode⟩ := mul_add_inj hin hin' hw
    exact ⟨hi, Fin.ext hκ, rfl, hnode⟩
  · exact absurd (congrArg Adrs.type h) (by simp only [forsFields_type]; decide)
  · exact absurd (congrArg Adrs.type h) (by simp only [forsFields_type]; decide)
  · obtain ⟨hi, -, hz, hw⟩ := forsFields_inj (by decide) (by decide) (by omega) (by omega)
      (forsWord_lt (by omega) hn (by omega)) (forsWord_lt (by omega) hn' (by omega)) h
    obtain ⟨hκ, hnode⟩ := mul_add_inj hn hn' hw
    exact ⟨hi, Fin.ext hκ, hz, hnode⟩

/-- The type of a FORS node's address: `3`, or `10` for a node outside its tree's level. -/
theorem forsNodeFields_type (index : Index) (κ : FTree) (height node : Nat) :
    (forsNodeFields index κ height node).type = BitVec.ofNat 8 3 ∨
      (forsNodeFields index κ height node).type = BitVec.ofNat 8 10 := by
  unfold forsNodeFields
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

/-- No two seed derivations share an address. -/
theorem deriveFields_injective : Function.Injective keygenDomainFields := by
  intro left right h
  have htype := congrArg Adrs.type h
  have hk := Params.forsTrees_le; have ha := Params.forsHeight_le
  cases left <;> cases right <;>
    simp only [keygenDomainFields, keyFields_type, forsFields_type, makeAdrs_type] at htype <;>
    try (exact absurd (ofNat_inj_of_lt (w := 8) (by decide) (by decide) htype) (by decide))
  · rename_i lay tree leaf chain lay' tree' leaf' chain'
    obtain ⟨hl, ht, he, -, hc, -⟩ := keyFields_inj (by decide) (by decide)
      (chain.isLt.trans (by decide)) (chain'.isLt.trans (by decide)) (by decide) (by decide) h
    cases hl; cases ht; cases he; cases Fin.ext hc; rfl
  · rename_i index κ leaf index' κ' leaf'
    have hl := leaf.isLt; have hl' := leaf'.isLt
    obtain ⟨hi, -, -, hw⟩ := forsFields_inj (by decide) (by decide) (by decide) (by decide)
      (forsWord_lt (by have := κ.isLt; omega) hl ha) (forsWord_lt (by have := κ'.isLt; omega) hl' ha) h
    obtain ⟨hκ, hleaf⟩ := mul_add_inj hl hl' hw
    cases hi; cases Fin.ext hκ; cases Fin.ext hleaf; rfl
  · rename_i level level'
    have hw := congrArg Adrs.word2 h
    simp only [keygenDomainFields, makeAdrs] at hw
    have := totalHeight_le_28; have := maxLayerHeight_le
    cases Fin.ext (ofNat_inj_of_lt (w := 32) (level.isLt.trans (by omega))
      (level'.isLt.trans (by omega)) hw)
    rfl

/-- No two seed-derivation queries have the same input unless their full arguments agree. -/
theorem keygenInput_injective {parameter parameter' : PublicParameter}
    {domain domain' : KeygenDomain} {seed seed' : MasterSeed}
    (h : keygenHashInput parameter domain seed = keygenHashInput parameter' domain' seed') :
    parameter = parameter' ∧ domain = domain' ∧ seed = seed' := by
  obtain ⟨hfields, hp, hs⟩ := fieldInput_injective h
  exact ⟨hp, deriveFields_injective hfields, Vector.toList_inj.mp hs⟩

/-- The types a hash domain's address may take: `0` to `4`, `7`, and the escape `10`. -/
theorem hashDomainFields_type (hash : HashDomain) :
    ∃ t ∈ ([0, 1, 2, 3, 4, 7, 10] : List Nat), (hashDomainFields hash).type = BitVec.ofNat 8 t := by
  cases hash <;> simp only [hashDomainFields, keyFields_type, forsFields_type, makeAdrs_type]
  · exact ⟨0, by simp, rfl⟩
  · exact ⟨1, by simp, rfl⟩
  · exact ⟨2, by simp, rfl⟩
  · exact ⟨7, by simp, rfl⟩
  · rcases forsNodeFields_type _ _ _ _ with h | h <;> rw [h] <;> simp
  · rcases forsNodeFields_type _ _ _ _ with h | h <;> rw [h] <;> simp
  · exact ⟨4, by simp, rfl⟩

/-- The types a seed derivation's address may take: `5`, `6` and `8`. -/
theorem keygenDomainFields_type (derive : KeygenDomain) :
    ∃ t ∈ ([5, 6, 8] : List Nat), (keygenDomainFields derive).type = BitVec.ofNat 8 t := by
  cases derive <;> simp only [keygenDomainFields, keyFields_type, forsFields_type, makeAdrs_type]
  · exact ⟨5, by simp, rfl⟩
  · exact ⟨6, by simp, rfl⟩
  · exact ⟨8, by simp, rfl⟩

/-- Every verification-domain type is distinct from every seed-derivation type. -/
theorem derive_type_ne_hash_type (derive : KeygenDomain) (hash : HashDomain) :
    (keygenDomainFields derive).type ≠ (hashDomainFields hash).type := by
  obtain ⟨t, ht, h⟩ := keygenDomainFields_type derive
  obtain ⟨t', ht', h'⟩ := hashDomainFields_type hash
  rw [h, h']
  intro heq
  have := ofNat_inj_of_lt (w := 8) (by simp at ht; omega) (by simp at ht'; omega) heq
  simp at ht ht'
  omega

/-- Seed derivation cannot be confused with any verifier hash input, even across parameters. -/
theorem keygenInput_ne_hashInput (parameter parameter' : PublicParameter)
    (derive : KeygenDomain) (hash : HashDomain) (seed : MasterSeed) (payload : HashInput) :
    keygenHashInput parameter derive seed ≠ tweakableHashInput parameter' hash payload :=
  Completeness.fieldInput_ne_of_type_ne_across parameter parameter'
    (derive_type_ne_hash_type derive hash) _ _

/-! ### Separation by length

The unaddressed inputs (`keySeedInput`, `randomizerHashInput`, `messageDigestInput`) start with no
`PK.seed || ADRS`, so they are told apart from each other and from the addressed ones by their
lengths: 65, 128 and `132` to `135` bytes, against `40 + payload` for a tweakable hash and 72 for a
seed derivation. -/

theorem keySeedInput_length (seed : MasterSeed) (domain : Nat) : (keySeedInput seed domain).length = 65 := by
  simp [keySeedInput, seedTag, adrsBytes_length]

theorem contextString_length : contextString.length = 40 := rfl

theorem framedMessage_length (message : Message) : (framedMessage message).length = 78 := by
  simp [framedMessage, contextString_length]

theorem randomizerHashInput_length (prf : HashOutput) (parameter : PublicParameter) (message : Message) :
    (randomizerHashInput prf parameter message).length = 128 := by
  simp only [randomizerHashInput, List.length_append, bytesLE_length, framedMessage_length]

theorem messageDigestInput_length (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) :
    (messageDigestInput parameter root message randomness call).length = 132 + call.val := by
  simp only [messageDigestInput, List.length_append, valueBytes_length, framedMessage_length,
    List.length_replicate]

/-- At most four digest calls: `m ≤ 96 + 4 + 4` bytes. -/
theorem digestCall_lt (call : DigestCall) : call.val < 4 := by
  have := call.isLt
  have hk : forsTrees * forsHeight ≤ 64 * 12 := Nat.mul_le_mul Params.forsTrees_le Params.forsHeight_le
  have := bottomHeight_le; have := totalHeight_le_28
  unfold digestCalls digestBytes mdBytes treeIndexBytes leafIndexBytes at *
  omega

theorem keySeedInput_ne_tweakableHashInput (seed : MasterSeed) (index : Nat) (parameter : PublicParameter)
    (domain : HashDomain) {payload : HashInput} (hpayload : payload.length ≠ 25) :
    keySeedInput seed index ≠ tweakableHashInput parameter domain payload := fun h => by
  have := congrArg List.length h
  rw [keySeedInput_length, tweakableHashInput_length] at this
  omega

theorem randomizerHashInput_ne_tweakableHashInput (prf : HashOutput) (parameter parameter' : PublicParameter)
    (message : Message) (domain : HashDomain) {payload : HashInput} (hpayload : payload.length ≠ 88) :
    randomizerHashInput prf parameter message ≠ tweakableHashInput parameter' domain payload := fun h => by
  have := congrArg List.length h
  rw [randomizerHashInput_length, tweakableHashInput_length] at this
  omega

/-- A message-digest input, of `132` to `135` bytes, is no tweakable input whose payload has other
than `92` to `95` bytes. -/
theorem messageDigestInput_ne_tweakableHashInput (parameter parameter' : PublicParameter) (root : Digest)
    (message : Message) (randomness : Randomness) (call : DigestCall) (domain : HashDomain)
    {payload : HashInput} (hpayload : payload.length < 92 ∨ 96 ≤ payload.length) :
    messageDigestInput parameter root message randomness call ≠ tweakableHashInput parameter' domain payload :=
  fun h => by
    have hlen := congrArg List.length h
    have := digestCall_lt call
    rw [messageDigestInput_length, tweakableHashInput_length] at hlen
    omega

theorem keySeedInput_ne_keygenHashInput (seed seed' : MasterSeed) (index : Nat) (parameter : PublicParameter)
    (domain : KeygenDomain) : keySeedInput seed index ≠ keygenHashInput parameter domain seed' := fun h => by
  have := congrArg List.length h
  rw [keySeedInput_length, keygenHashInput_length] at this
  omega

theorem randomizerHashInput_ne_keygenHashInput (prf : HashOutput) (parameter parameter' : PublicParameter)
    (message : Message) (domain : KeygenDomain) (seed : MasterSeed) :
    randomizerHashInput prf parameter message ≠ keygenHashInput parameter' domain seed := fun h => by
  have := congrArg List.length h
  rw [randomizerHashInput_length, keygenHashInput_length] at this
  omega

theorem keySeedInput_ne_randomizerHashInput (seed : MasterSeed) (index : Nat) (prf : HashOutput)
    (parameter : PublicParameter) (message : Message) :
    keySeedInput seed index ≠ randomizerHashInput prf parameter message := fun h => by
  have := congrArg List.length h
  rw [keySeedInput_length, randomizerHashInput_length] at this
  omega

/-! ### Injectivity of the unaddressed inputs -/

/-- The key-seed input determines the seed and, below `2^32`, the domain word. -/
theorem keySeedInput_injective {seed seed' : MasterSeed} {domain domain' : Nat} (hd : domain < 2 ^ 32)
    (hd' : domain' < 2 ^ 32) (h : keySeedInput seed domain = keySeedInput seed' domain') :
    seed = seed' ∧ domain = domain' := by
  unfold keySeedInput at h
  obtain ⟨hprefix, hseed⟩ := List.append_inj h (by simp [adrsBytes_length])
  have haddress := adrsBytes_injective (List.append_cancel_left hprefix)
  refine ⟨Vector.toList_inj.mp hseed, ?_⟩
  have := congrArg Adrs.word2 haddress
  simp only [keysFields, makeAdrs] at this
  exact ofNat_inj_of_lt hd hd' this

theorem framedMessage_injective {message message' : Message}
    (h : framedMessage message = framedMessage message') : message = message' :=
  HashSig.Message.toList_bytes_injective (List.append_cancel_left h)

/-- The randomizer input determines `SK.prf`, `PK.seed` and the message. -/
theorem randomizerHashInput_injective {prf prf' : HashOutput} {parameter parameter' : PublicParameter}
    {message message' : Message}
    (h : randomizerHashInput prf parameter message = randomizerHashInput prf' parameter' message') :
    prf = prf' ∧ parameter = parameter' ∧ message = message' := by
  unfold randomizerHashInput at h
  obtain ⟨hprefix, hmessage⟩ := List.append_inj' h (by rw [framedMessage_length, framedMessage_length])
  obtain ⟨hprf, hparameter⟩ := List.append_inj' hprefix (by simp [bytesLE_length])
  exact ⟨bytesLE_injective hprf, bytesLE_injective hparameter, framedMessage_injective hmessage⟩

/-- A message-digest input determines every argument, the call included. -/
theorem messageDigestInput_injective {parameter parameter' : PublicParameter} {root root' : Digest}
    {message message' : Message} {randomness randomness' : Randomness} {call call' : DigestCall}
    (h : messageDigestInput parameter root message randomness call =
      messageDigestInput parameter' root' message' randomness' call') :
    parameter = parameter' ∧ root = root' ∧ message = message' ∧ randomness = randomness' ∧
      call = call' := by
  unfold messageDigestInput at h
  obtain ⟨h, hcall⟩ := List.append_inj h (by simp [valueBytes_length, framedMessage_length])
  obtain ⟨h, hmessage⟩ := List.append_inj' h (by rw [framedMessage_length, framedMessage_length])
  obtain ⟨h, hroot⟩ := List.append_inj' h (by simp [valueBytes_length])
  obtain ⟨hrandomness, hparameter⟩ := List.append_inj' h (by simp [valueBytes_length])
  refine ⟨valueBytes_injective hparameter, valueBytes_injective hroot, framedMessage_injective hmessage,
    valueBytes_injective hrandomness, Fin.ext ?_⟩
  simpa using congrArg List.length hcall

end FORS.Security
end

/-! ## Landing -/
@[expose] public section

/-! Exact probability that a fresh message digest lands in the kept subtree; a full key keeps every index. -/

open OracleComp OracleSpec ENNReal

namespace FORS

variable [Params]

theorem subtreePosition_lt (parameter : PublicParameter) :
    subtreePosition parameter < 2 ^ (totalHeight - subtreeHeight) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem subtree_size_mul : 2 ^ (totalHeight - subtreeHeight) * 2 ^ subtreeHeight =
    (2 : Nat) ^ totalHeight := by
  rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]

/-- Local leaf numbers enumerate exactly the leaves accepted by the grinding test. -/
def keptLeafEquiv (parameter : PublicParameter) :
    Fin (2 ^ subtreeHeight) ≃ {i : Index // Landed parameter i} where
  toFun j := ⟨⟨subtreePosition parameter * 2 ^ subtreeHeight + j.val, by
    have hj := j.isLt
    have hs := subtreePosition_lt parameter
    have hmul := Nat.mul_le_mul_right (2 ^ subtreeHeight) (Nat.succ_le_of_lt hs)
    rw [subtree_size_mul] at hmul
    rw [Nat.succ_mul] at hmul
    omega⟩, by
      change (subtreePosition parameter * 2 ^ subtreeHeight + j.val) / 2 ^ subtreeHeight = _
      rw [Nat.mul_comm (subtreePosition parameter), Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt j.isLt, Nat.add_zero]⟩
  invFun i := ⟨i.val.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  left_inv j := by
    apply Fin.ext
    change (subtreePosition parameter * 2 ^ subtreeHeight + j.val) % 2 ^ subtreeHeight = j.val
    simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    change subtreePosition parameter * 2 ^ subtreeHeight + i.val.val % 2 ^ subtreeHeight = _
    rw [← i.property, Nat.mul_comm, Nat.div_add_mod]

/-- A full key keeps the whole top layer: its subtree is the first and only one. -/
theorem subtreePosition_eq_zero (parameter : PublicParameter) : subtreePosition parameter = 0 := by
  unfold subtreePosition
  rw [Params.full, Nat.sub_self, pow_zero, Nat.mod_one]

/-- A full key keeps every index. -/
theorem landed_full (parameter : PublicParameter) (index : Index) : Landed parameter index := by
  unfold Landed
  rw [subtreePosition_eq_zero, Params.full, Nat.div_eq_of_lt index.isLt]

end FORS
end

/-! ## Correctness -/
@[expose] public section

/-! What the honest signer's runs are on a fixed hash function, for every height and shape: each
layer's signature, the threaded layers, and the parts of an assembled signature. -/

open OracleComp

namespace FORS.Completeness

variable [Params]

open Concrete Seeded

attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

variable (f : QueryImpl HashSpec Id)

def layerMessageValue (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer) : HashInput :=
  evalWithAnswerFn f (Seeded.layerMessage secretKey index lay : OracleComp HashSpec HashInput)

theorem signLayer_spec (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer)
    {part : LayerSignature lay}
    (h : evalWithAnswerFn f (Seeded.signLayer secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) = some part) :
    evalWithAnswerFn f (otsSign secretKey.parameter lay (treeIndexAt index lay)
        (leafIndexAt index lay) secretKey.seed (layerMessageValue f secretKey index lay)
        : OracleComp HashSpec (Option (Counter × (ChainIndex → Digest))))
        = some (part.counter, part.chainValues)
      ∧ part.path = evalWithAnswerFn f (Seeded.treePath secretKey.parameter lay
          (treeIndexAt index lay) secretKey.seed (leafIndexAt index lay)
          : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) := by
  simp only [layerMessageValue, Seeded.signLayer, Seeded.signLayerWith, evalWithAnswerFn_bind] at h ⊢
  cases hots : evalWithAnswerFn f (otsSign secretKey.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) secretKey.seed
      (evalWithAnswerFn f (Seeded.layerMessage secretKey index lay : OracleComp HashSpec HashInput))
      : OracleComp HashSpec (Option (Counter × (ChainIndex → Digest)))) with
  | none =>
      rw [hots] at h
      simp at h
  | some result =>
      rw [hots] at h
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩

/-- The top layer's tree on the path of every index is the root tree. -/
theorem treeIndexAt_top (index : Index) : treeIndexAt index topLayer = rootTree := by
  apply Fin.ext
  change index.val / 2 ^ (heightBelow topLayer + layerHeight topLayer) = 0
  rw [layerHeight_top, maxLayerHeight_add]
  exact Nat.div_eq_of_lt index.isLt

/-- The message of a layer above the bottom one is the root of the tree below on the path. -/
theorem layerMessageValue_above (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer)
    (hbelow : lay.val + 1 < numLayers) :
    layerMessageValue f secretKey index lay = rootPayload (evalWithAnswerFn f
      (Seeded.treeRoot secretKey.parameter ⟨lay.val + 1, hbelow⟩
        (treeIndexAt index ⟨lay.val + 1, hbelow⟩) secretKey.seed : OracleComp HashSpec Digest)) := by
  simp only [layerMessageValue, Seeded.layerMessage, Seeded.keyMessage, dite_eq_left hbelow,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, childTree_path_above index lay hbelow]

/-- The message of the bottom layer is the FORS public key. -/
theorem layerMessageValue_bottom (secretKey : Seeded.SecretKey) (index : Index) :
    layerMessageValue f secretKey index bottomLayer = rootPayload (evalWithAnswerFn f
      (Seeded.forsKey secretKey.parameter index secretKey.seed : OracleComp HashSpec Digest)) := by
  have h : ¬(bottomLayer.val + 1 < numLayers) := by
    change ¬(numLayers - 1 + 1 < numLayers); have := numLayers_pos; omega
  simp only [layerMessageValue, Seeded.layerMessage, Seeded.keyMessage, dite_eq_right h,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure, childTree_path_bottom]

def digestValue (secretKey : Seeded.SecretKey) (message : Message) (randomness : Randomness) :
    MessageDigest :=
  evalWithAnswerFn f (messageDigest secretKey.parameter secretKey.root message randomness
    : OracleComp HashSpec MessageDigest)

/-- `some` of every value when every computation succeeds, `none` otherwise. -/
def allSome {n : Nat} {α : Fin n → Type} (values : (i : Fin n) → Option (α i)) :
    Option ((i : Fin n) → α i) :=
  if h : ∀ i, (values i).isSome then some fun i => (values i).get (h i) else none

theorem allSome_map {n : Nat} {α β : Fin n → Type} (values : (i : Fin n) → Option (α i))
    (g : (i : Fin n) → α i → β i) :
    (allSome fun i => (values i).map (g i)) = (allSome values).map fun found i => g i (found i) := by
  unfold allSome
  by_cases h : ∀ i, (values i).isSome
  · rw [dite_eq_left h, dite_eq_left (fun i => by simpa using h i)]
    simp only [Option.map_some]
    congr 1
    funext i
    exact Option.get_map
  · rw [dite_eq_right h, dite_eq_right (fun h' => h fun i => by simpa using h' i)]
    rfl

theorem allSome_spec {n : Nat} {α : Fin n → Type} {values : (i : Fin n) → Option (α i)}
    {results : (i : Fin n) → α i} (h : allSome values = some results) : ∀ i, values i = some (results i) := by
  unfold allSome at h
  split at h
  next hall =>
      simp only [Option.some.injEq] at h
      subst h
      intro i
      simp
  next => exact absurd h (by simp)

/-- The threaded sequence of computations each started from `state` at its index, every one below
the first handing the next the state of the index below it, is the sequence of their values. -/
theorem eval_sequenceThread {σ : Type} (state : Nat → σ) : ∀ {n : Nat} {α : Fin n → Type}
    (computation : (i : Fin n) → σ → OracleComp HashSpec (Option (α i × σ))),
    (∀ (i : Fin n) (value : α i) (next : σ), i.val ≠ 0 →
      evalWithAnswerFn f (computation i (state i.val)) = some (value, next) → next = state (i.val - 1)) →
    evalWithAnswerFn f (sequenceThread computation (state (n - 1))) =
      allSome fun i => (evalWithAnswerFn f (computation i (state i.val))).map Prod.fst
  | 0, _, _, _ => by
      simp only [sequenceThread, evalWithAnswerFn_pure, allSome]
      rw [dite_eq_left (fun i => Fin.elim0 i)]
      congr 1
      funext i
      exact Fin.elim0 i
  | n + 1, α, computation, hnext => by
      have ih := eval_sequenceThread state (α := fun i => α i.castSucc)
        (fun i => computation i.castSucc) (fun i => hnext i.castSucc)
      rw [Nat.add_sub_cancel]
      simp only [sequenceThread, evalWithAnswerFn_bind]
      cases hhead : evalWithAnswerFn f (computation (Fin.last n) (state n)) with
      | none =>
          simp only [evalWithAnswerFn_pure, allSome]
          rw [dite_eq_right (fun h => by simpa [hhead] using h (Fin.last n))]
      | some pair =>
          obtain ⟨last, next⟩ := pair
          have hstate : evalWithAnswerFn f (sequenceThread (α := fun i => α i.castSucc)
              (fun i => computation i.castSucc) next) =
              allSome fun i : Fin n => (evalWithAnswerFn f (computation i.castSucc
                (state i.val))).map Prod.fst := by
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn
              simp only [sequenceThread, evalWithAnswerFn_pure, allSome]
              rw [dite_eq_left (fun i => Fin.elim0 i)]
              congr 1
              funext i
              exact Fin.elim0 i
            · rw [hnext (Fin.last n) last next (by simp; omega) hhead]
              exact ih
          simp only [evalWithAnswerFn_bind, hstate, allSome]
          by_cases hall : ∀ i : Fin n,
              ((evalWithAnswerFn f (computation i.castSucc (state i.val))).map Prod.fst).isSome
          · rw [dite_eq_left hall]
            simp only [evalWithAnswerFn_pure]
            have hall' : ∀ i : Fin (n + 1),
                ((evalWithAnswerFn f (computation i (state i.val))).map Prod.fst).isSome := by
              intro i
              refine Fin.lastCases ?_ (fun j => by simpa using hall j) i
              simp [hhead]
            rw [dite_eq_left hall']
            congr 1
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp [hhead]
            · simp
          · rw [dite_eq_right hall]
            simp only [evalWithAnswerFn_pure]
            rw [dite_eq_right (fun h => hall fun i => by simpa using h i.castSucc)]

/-- The accepting counter recovers the honest leaf, and the path folds to the root of the layer's
tree, for a layer signature on its own. -/
theorem eval_layerRecover (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer)
    (hland : Landed secretKey.parameter index) {part : LayerSignature lay}
    (h : evalWithAnswerFn f (Seeded.signLayer secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) = some part) :
    evalWithAnswerFn f (layerRecover secretKey.parameter index lay
        (layerMessageValue f secretKey index lay) part : OracleComp HashSpec (Option Digest))
      = some (evalWithAnswerFn f (treeRoot secretKey.parameter lay (treeIndexAt index lay)
          secretKey.seed : OracleComp HashSpec Digest)) := by
  obtain ⟨hots, hpath⟩ := signLayer_spec f secretKey index lay h
  have hleaf : evalWithAnswerFn f (otsLeaf secretKey.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) (layerMessageValue f secretKey index lay) part.counter part.chainValues
      : OracleComp HashSpec (Option Digest)) =
      some (node f secretKey.parameter lay (treeIndexAt index lay) secretKey.seed 0
        (leafIndexAt index lay).val) := by
    rw [eval_otsLeaf_of_otsSign f secretKey.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) secretKey.seed _ hots, node_zero]
  have hfold : evalWithAnswerFn f (treeFold secretKey.parameter lay (treeIndexAt index lay)
      (leafIndexAt index lay) (partPath part) (layerHeight lay)
      (node f secretKey.parameter lay (treeIndexAt index lay) secretKey.seed 0
        (leafIndexAt index lay).val) : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (treeRoot secretKey.parameter lay (treeIndexAt index lay)
        secretKey.seed : OracleComp HashSpec Digest) := by
    apply eval_treeFold_pruned_path f _ _ _ _ _ (kept_leafIndexAt secretKey.parameter index hland lay)
    intro level hlevel
    rw [partPath, dite_eq_left hlevel, hpath]
  simp only [layerRecover, evalWithAnswerFn_bind, hleaf, hfold, evalWithAnswerFn_pure]

/-- The layer above a layer below the top. -/
def aboveLayer (lay : Layer) (_h : lay.val ≠ 0) : Layer := ⟨lay.val - 1, by have := lay.isLt; omega⟩

/-- What the key of a layer signs, as a digest: the root of the tree below, or the FORS public key
at the bottom layer. -/
def belowValue (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer) : Digest :=
  if hbelow : lay.val + 1 < numLayers then
    evalWithAnswerFn f (Seeded.treeRoot secretKey.parameter ⟨lay.val + 1, hbelow⟩
      (treeIndexAt index ⟨lay.val + 1, hbelow⟩) secretKey.seed : OracleComp HashSpec Digest)
  else evalWithAnswerFn f (Seeded.forsKey secretKey.parameter index secretKey.seed
    : OracleComp HashSpec Digest)

theorem rootPayload_belowValue (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer) :
    rootPayload (belowValue f secretKey index lay) = layerMessageValue f secretKey index lay := by
  unfold belowValue
  by_cases hbelow : lay.val + 1 < numLayers
  · rw [dite_eq_left hbelow, layerMessageValue_above f secretKey index lay hbelow]
  · rw [dite_eq_right hbelow]
    have hlay : lay = bottomLayer := Fin.ext (by change lay.val = numLayers - 1; omega)
    subst hlay
    rw [layerMessageValue_bottom]

/-- Above a layer below the top, what is signed is that layer's root. -/
theorem belowValue_aboveLayer (secretKey : Seeded.SecretKey) (index : Index) (lay : Layer)
    (h : lay.val ≠ 0) :
    belowValue f secretKey index (aboveLayer lay h) = evalWithAnswerFn f (Seeded.treeRoot
      secretKey.parameter lay (treeIndexAt index lay) secretKey.seed : OracleComp HashSpec Digest) := by
  have hbelow : (aboveLayer lay h).val + 1 < numLayers := by
    simp only [aboveLayer]; have := lay.isLt; omega
  have hlay : (⟨(aboveLayer lay h).val + 1, hbelow⟩ : Layer) = lay :=
    Fin.ext (by simp only [aboveLayer]; omega)
  unfold belowValue
  rw [dite_eq_left hbelow, hlay]

/-- One step of the signer from the honest value below its layer: the layer's signature, and the
honest value below the layer above (the same value at the top, which has none above). -/
theorem eval_layerStep (secretKey : Seeded.SecretKey) (index : Index)
    (hland : Landed secretKey.parameter index) (lay : Layer) :
    evalWithAnswerFn f (Seeded.layerStep secretKey index lay (belowValue f secretKey index lay)
        : OracleComp HashSpec (Option (LayerSignature lay × Digest))) =
      (evalWithAnswerFn f (Seeded.signLayer secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay)))).map fun part =>
        (part, if h : lay.val = 0 then belowValue f secretKey index lay
          else belowValue f secretKey index (aboveLayer lay h)) := by
  have hsign : evalWithAnswerFn f (Seeded.signLayer secretKey index lay
      : OracleComp HashSpec (Option (LayerSignature lay))) =
      evalWithAnswerFn f (Seeded.signLayerWith secretKey index lay
        (rootPayload (belowValue f secretKey index lay))
        : OracleComp HashSpec (Option (LayerSignature lay))) := by
    rw [rootPayload_belowValue]
    simp only [Seeded.signLayer, evalWithAnswerFn_bind, layerMessageValue]
  rw [Seeded.layerStep, evalWithAnswerFn_bind]
  cases hpart : evalWithAnswerFn f (Seeded.signLayerWith secretKey index lay
      (rootPayload (belowValue f secretKey index lay))
      : OracleComp HashSpec (Option (LayerSignature lay))) with
  | none => simp [hsign, hpart]
  | some part =>
      have hspec : evalWithAnswerFn f (Seeded.signLayer secretKey index lay
          : OracleComp HashSpec (Option (LayerSignature lay))) = some part := hsign.trans hpart
      rw [hsign, hpart]
      dsimp only
      by_cases htop : lay.val = 0
      · simp [htop]
      · rw [ite_eq_right htop, dite_eq_right htop, rootPayload_belowValue]
        simp only [evalWithAnswerFn_bind, eval_layerRecover f secretKey index lay hland hspec,
          evalWithAnswerFn_pure, Option.map_some, belowValue_aboveLayer]

/-- The signer's layers, threaded from the FORS public key up, are the layers' signatures. -/
theorem eval_signLayers (secretKey : Seeded.SecretKey) (index : Index)
    (hland : Landed secretKey.parameter index) :
    evalWithAnswerFn f (sequenceThread (fun lay below => Seeded.layerStep secretKey index lay below)
        (evalWithAnswerFn f (Seeded.forsKey secretKey.parameter index secretKey.seed
          : OracleComp HashSpec Digest))
        : OracleComp HashSpec (Option ((lay : Layer) → LayerSignature lay))) =
      allSome fun lay => evalWithAnswerFn f (Seeded.signLayer secretKey index lay
        : OracleComp HashSpec (Option (LayerSignature lay))) := by
  let state : Nat → Digest := fun v =>
    if h : v < numLayers then belowValue f secretKey index ⟨v, h⟩ else 0
  have hstate : ∀ lay : Layer, state lay.val = belowValue f secretKey index lay := fun lay => by
    simp only [state, dite_eq_left lay.isLt]
  have hbottom : evalWithAnswerFn f (Seeded.forsKey secretKey.parameter index secretKey.seed
      : OracleComp HashSpec Digest) = state (numLayers - 1) := by
    rw [show numLayers - 1 = bottomLayer.val from rfl, hstate, belowValue,
      dite_eq_right (by change ¬(numLayers - 1 + 1 < numLayers); omega)]
  rw [hbottom, eval_sequenceThread f state (fun lay below => Seeded.layerStep secretKey index lay below)]
  · congr 1
    funext lay
    rw [hstate lay, eval_layerStep f secretKey index hland lay, Option.map_map]
    cases evalWithAnswerFn f (Seeded.signLayer secretKey index lay
      : OracleComp HashSpec (Option (LayerSignature lay))) <;> rfl
  · intro lay part next hlay h
    rw [hstate lay, eval_layerStep f secretKey index hland lay] at h
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, hnext⟩ := h
    rw [← hnext, dite_eq_right hlay, ← hstate]
    rfl

attribute [local irreducible] Seeded.signDigestLoop Seeded.signLayer Seeded.forsOpen
  Seeded.treePath Seeded.treeNode sequenceFin Seeded.forsKey Seeded.treeRoot
  Seeded.spineNode

/-- Successful assembly has the same WOTS, FORS and path invariants as seeded signing. -/
theorem finishSign_spec (secretKey : Seeded.SecretKey) (message : Message)
    (randomness : Randomness) {signature : Signature}
    (hland : Landed secretKey.parameter (digestIndex (digestValue f secretKey message randomness)))
    (h : evalWithAnswerFn f (Seeded.finishSign secretKey message randomness) = some signature) :
    Landed secretKey.parameter (digestIndex (digestValue f secretKey message signature.randomness))
      ∧ signature.fors = evalWithAnswerFn f (Seeded.forsOpen secretKey.parameter
          (digestIndex (digestValue f secretKey message signature.randomness))
          (digestLeaves (digestValue f secretKey message signature.randomness)) secretKey.seed
          : OracleComp HashSpec (FTree → TreeOpening))
      ∧ ∀ lay : Layer, evalWithAnswerFn f (Seeded.signLayer secretKey
          (digestIndex (digestValue f secretKey message signature.randomness)) lay
          : OracleComp HashSpec (Option (LayerSignature lay))) = some (signature.layers lay) := by
  rw [Seeded.finishSign] at h
  simp only [evalWithAnswerFn_bind, eval_forsPublicKey_forsRecover] at h
  rw [eval_signLayers f secretKey _ (landed_full _ _)] at h
  split at h
  next layers hlayers =>
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at h
    subst h
    exact ⟨hland, rfl, allSome_spec hlayers⟩
  next => exact absurd h (by simp)

end FORS.Completeness
end

/-! ## Landed digest -/
@[expose] public section

section

/-!
The candidate's message-digest calls: FIPS 205's Algorithm 19 reads every digest bit from a distinct bit of
their bytes, so uniform calls give the uniform digest law.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security

variable [Params]
open Concrete

/-- The oracle blocks induce exactly the uniform digest law. -/
theorem evalDist_digestBlock_uniform :
    (truncateMessageDigest <$> ($ᵗ (DigestCall → HashOutput) : ProbComp (DigestCall → HashOutput))) =ᵈ
      ($ᵗ MessageDigest : ProbComp MessageDigest) :=
  evalDist_truncateMessageDigest_uniform

/-- The exact byte string queried for a digest call. -/
abbrev digestInput (parameter : PublicParameter) (root : Digest) (message : Message)
    (randomness : Randomness) (call : DigestCall) : HashInput :=
  messageDigestInput parameter root message randomness call

end FORS.Security

end

section

/-!
The kept view of a digest (its local index in the kept subtree and the leaves of all `k` trees), and
the law of a fresh uniform digest that lands: landing with a kept view in a set costs exactly the
reciprocal number of subtrees times the uniform probability of that set.
-/

namespace FORS.Lifetime

variable [Params]

open OracleComp OracleSpec ENNReal Concrete

abbrev KeptDigestView := Fin (2 ^ subtreeHeight) × (FTree → FLeaf)

/-- The local index and the `k` leaves, defined even for a rejected global index. -/
def localFullView (view : FullDigestView) : KeptDigestView :=
  (⟨view.1.val % 2 ^ subtreeHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩, view.2)

def keptViewEquiv (parameter : PublicParameter) :
    KeptDigestView ≃ {view : FullDigestView // Landed parameter view.1} where
  toFun view := ⟨((keptLeafEquiv parameter view.1).val, view.2),
    (keptLeafEquiv parameter view.1).property⟩
  invFun view := localFullView view.val
  left_inv view := by
    apply Prod.ext
    · exact (keptLeafEquiv parameter).left_inv view.1
    · rfl
  right_inv view := by
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((keptLeafEquiv parameter).right_inv ⟨view.val.1, view.property⟩)
    · rfl

theorem local_keptView (parameter : PublicParameter) (view : KeptDigestView) :
    localFullView (keptViewEquiv parameter view).val = view :=
  (keptViewEquiv parameter).left_inv view

def keptFilteredEquiv (parameter : PublicParameter) (P : KeptDigestView → Prop) :
    {view : KeptDigestView // P view} ≃
      {view : FullDigestView // Landed parameter view.1 ∧ P (localFullView view)} where
  toFun view := ⟨(keptViewEquiv parameter view.val).val,
    (keptViewEquiv parameter view.val).property, by simpa only [local_keptView] using view.property⟩
  invFun view := ⟨localFullView view.val, view.property.2⟩
  left_inv view := by apply Subtype.ext; exact local_keptView parameter view.val
  right_inv view := by
    exact Subtype.ext (congrArg
      (fun v : {view : FullDigestView // Landed parameter view.1} => v.val)
      ((keptViewEquiv parameter).right_inv ⟨view.val, view.property.1⟩))

theorem fullDigestView_card_factor :
    Fintype.card FullDigestView = 2 ^ (totalHeight - subtreeHeight) *
      Fintype.card KeptDigestView := by
  simp only [FullDigestView, KeptDigestView, Fintype.card_prod, Fintype.card_fin,
    mul_assoc, ← subtree_size_mul]

def localDigestView (digest : MessageDigest) : KeptDigestView :=
  localFullView (fullDigestView digest)

/-- Joint event factorization: acceptance only costs the reciprocal number of subtrees. -/
theorem probEvent_landed_localDigest (parameter : PublicParameter)
    (P : KeptDigestView → Prop) [DecidablePred P] :
    Pr{let digest ← ($ᵗ MessageDigest : ProbComp MessageDigest)}[Landed parameter (digestIndex digest) ∧ P (localDigestView digest)] =
        ((2 ^ (totalHeight - subtreeHeight) : Nat) : ℝ≥0∞)⁻¹ *
          Pr{let x ← ($ᵗ KeptDigestView : ProbComp KeptDigestView)}[P x] := by
  have hpush := evalDist_fullDigestView_uniform.prEvent_eq
    (fun view : FullDigestView => Landed parameter view.1 ∧ P (localFullView view))
  simp only [prEvent_map] at hpush
  refine hpush.trans ?_
  rw [SampleableType.prEvent_uniformSample, SampleableType.prEvent_uniformSample, ← Fintype.card_subtype,
    ← Fintype.card_subtype, ← Fintype.card_congr (keptFilteredEquiv parameter P),
    fullDigestView_card_factor, Nat.cast_mul]
  simp only [div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
  ring

end FORS.Lifetime

end
end

/-! ## Verification cost -/
@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
Compression counts of the actual verifier's logged hash inputs, for each of three hashes. An
addressed input is `PK.seed || ADRS || payload` (`40 + |payload|` bytes), digest call `i` `132 + i` bytes,
and
every hash takes an `n`-byte input as it is:

* Keccak-256: `n / 136 + 1` Keccak-f permutations (the padding takes at least one byte);
* BLAKE2s: `⌈n / 64⌉` compressions (the last block is zero-padded, no padding byte);
* SHA-256: `⌈(n + 9) / 64⌉` compressions (at least 9 padding bytes).

The oracle's answers remain arbitrary; only the byte lengths are counted.
-/

open OracleComp OracleSpec Finset

namespace FORS.Cost

variable [Params]

open Concrete

/-- The hash of a configuration. -/
inductive HashFn where
  | keccak256
  | blake2s
  | sha256
deriving DecidableEq

/-- Compressions of a call on an `n`-byte model input. -/
def HashFn.cost : HashFn → Nat → Nat
  | .keccak256, n => n / 136 + 1
  | .blake2s, n => (n + 63) / 64
  | .sha256, n => (n + 9 + 63) / 64

variable (H : HashFn)

/-- Actual hash inputs on the execution selected by an arbitrary answer function. -/
def hashTrace {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) :
    List HashInput := ((simulateQ f.withLogging oa).run).2.map Sigma.fst

/-- Compression count of the actual execution, with input lengths including parameter and address. -/
def compressions {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) : Nat :=
  ((hashTrace f oa).map (fun input => H.cost input.length)).sum

@[simp] theorem hashTrace_pure {α : Type} (f : QueryImpl HashSpec Id) (x : α) :
    hashTrace f (pure x) = [] := rfl

@[simp] theorem hashTrace_query_bind {α : Type} (f : QueryImpl HashSpec Id)
    (input : HashInput) (next : HashOutput → OracleComp HashSpec α) :
    hashTrace f (liftM (HashSpec.query input) >>= next) =
      input :: hashTrace f (next (f input)) := by
  simp [hashTrace]
  rfl

theorem hashTrace_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    hashTrace f (oa >>= next) = hashTrace f oa ++
      hashTrace f (next (evalWithAnswerFn f oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind input rest ih =>
      rw [bind_assoc, hashTrace_query_bind, hashTrace_query_bind, ih,
        evalWithAnswerFn_bind,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from
          simulateQ_spec_query f input, List.cons_append]

@[simp] theorem compressions_pure {α : Type} (f : QueryImpl HashSpec Id) (x : α) :
    compressions H f (pure x) = 0 := rfl

theorem compressions_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    compressions H f (oa >>= next) = compressions H f oa +
      compressions H f (next (evalWithAnswerFn f oa)) := by
  simp [compressions, hashTrace_bind]

@[simp] theorem compressions_oracleHash (f : QueryImpl HashSpec Id) (input : HashInput) :
    compressions H f (oracleHash input : OracleComp HashSpec HashOutput) = H.cost input.length := by
  have h := hashTrace_query_bind f input pure
  rw [bind_pure, hashTrace_pure] at h
  simp [compressions, oracleHash, h]

@[simp] theorem compressions_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    compressions H f (Concrete.tweakableHash parameter domain payload) =
      H.cost (40 + payload.length) := by
  rw [Concrete.tweakableHash, compressions_bind, compressions_oracleHash,
    compressions_pure, Nat.add_zero, tweakableHashInput_length]

theorem compressions_sequenceFin {α : Type} {n : Nat} (f : QueryImpl HashSpec Id)
    (computation : Fin n → OracleComp HashSpec α) :
    compressions H f (sequenceFin computation) = ∑ i : Fin n, compressions H f (computation i) := by
  induction n with
  | zero => simp [sequenceFin]
  | succ n ih =>
      rw [sequenceFin, compressions_bind]
      simp only [compressions_bind, compressions_pure, Nat.add_zero, ih, Fin.sum_univ_succ]

/-- A chain step hashes 58 bytes, a node 76. -/
abbrev stepCost : Nat := H.cost 58
abbrev nodeCost : Nat := H.cost 76

theorem compressions_chainWalk (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (chain : ChainIndex)
    (start steps : Nat) (value : Digest) (hsteps : start + steps ≤ chainLength - 1) :
    compressions H f (chainWalk parameter lay tree leaf chain start steps value) = steps * stepCost H := by
  induction steps with
  | zero => simp [chainWalk]
  | succ steps ih =>
      rw [chainWalk, compressions_bind, dite_eq_left (by omega), compressions_tweakableHash,
        valueBytes_length, ih (by omega), Nat.succ_mul]

@[simp] theorem compressions_recoverChain (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (chain : ChainIndex) (digit : Digit) (value : Digest) :
    compressions H f (recoverChain parameter lay tree leaf chain digit value) =
      (chainLength - 1 - digit.val) * stepCost H := by
  apply compressions_chainWalk
  have := digit.isLt
  omega

/-- A one-time leaf hashes its 72 chain ends: 1,336 bytes. -/
@[simp] theorem compressions_leafHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (endpoints : ChainIndex → Digest) :
    compressions H f (leafHash parameter lay tree leaf endpoints) = H.cost 1336 := by
  rw [leafHash, compressions_tweakableHash, leafPayload_length]

/-- The encoding hashes the message and the counter: `40 + |M| + 4` bytes. -/
@[simp] theorem compressions_encode (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : HashInput) (counter : Counter) :
    compressions H f (encode parameter lay tree leaf message counter) =
      H.cost (40 + (message.length + 4)) := by
  simp only [encode, compressions_bind, compressions_tweakableHash, List.length_append,
    bytesBE_length, compressions_pure, Nat.add_zero]

theorem compressions_treeFold (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (path : Nat → Digest)
    (levels : Nat) (value : Digest) :
    compressions H f (treeFold parameter lay tree leaf path levels value) = levels * nodeCost H := by
  induction levels with
  | zero => simp [treeFold]
  | succ levels ih =>
      rw [treeFold, compressions_bind, ih, Nat.succ_mul]
      dsimp only
      split <;> simp [compressions_tweakableHash, nodePayload, valueBytes_length]

/-- One FORS tree: the leaf (58 bytes) and `a` folds up to the root. -/
def treeCost : Nat := stepCost H + forsHeight * nodeCost H

section Tree

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (κ : FTree)

@[simp] theorem compressions_forsLeafHash (leaf : FLeaf) (secret : Digest) :
    compressions H f (forsLeafHash parameter index κ leaf secret) = stepCost H := by
  rw [forsLeafHash, compressions_tweakableHash, valueBytes_length]

theorem compressions_forsFold (leaf : FLeaf) (path : Fin forsHeight → Digest)
    (levels : Nat) (hlevels : levels ≤ forsHeight) (value : Digest) :
    compressions H f (forsFold parameter index κ leaf path levels value) = levels * nodeCost H := by
  induction levels with
  | zero => simp [forsFold]
  | succ levels ih =>
      rw [forsFold, compressions_bind, ih (by omega), dite_eq_left (by omega), Nat.succ_mul]
      dsimp only
      split <;> simp [compressions_tweakableHash, nodePayload, valueBytes_length]

@[simp] theorem compressions_treeRecover (leaf : FLeaf) (opening : TreeOpening) :
    compressions H f (treeRecover parameter index κ leaf opening) = treeCost H := by
  rw [treeRecover, compressions_bind, compressions_forsLeafHash,
    compressions_forsFold H f parameter index κ _ _ _ le_rfl, treeCost]

end Tree

/-- The FORS recovery: `k` trees. -/
@[simp] theorem compressions_forsRecover (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    compressions H f (forsRecover parameter index leaves opening) = forsTrees * treeCost H := by
  rw [forsRecover, compressions_sequenceFin]
  simp only [compressions_treeRecover, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `T_k` hashes the `k` roots: `40 + 18 k` bytes. -/
@[simp] theorem compressions_forsPublicKey (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (roots : ForsKey) :
    compressions H f (forsPublicKey parameter index roots) = H.cost (40 + 18 * forsTrees) := by
  rw [forsPublicKey, compressions_tweakableHash, rootsPayload_length]

/-- The digest calls: call `i` hashes `132 + i` bytes. -/
def digestCost : Nat := ∑ call : DigestCall, H.cost (132 + call.val)

@[simp] theorem compressions_messageDigest (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (root : Digest) (message : Message) (randomness : Randomness) :
    compressions H f (messageDigest parameter root message randomness) = digestCost H := by
  simp only [messageDigest, compressions_bind, compressions_sequenceFin, messageDigestCall,
    compressions_oracleHash, Security.messageDigestInput_length, compressions_pure, Nat.add_zero, digestCost]

theorem encode_valid (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) (word : Encoding)
    (hword : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some word) : TargetSum.Valid word := by
  simp only [encode, evalWithAnswerFn_bind, evalWithAnswerFn_pure] at hword
  unfold TargetSum.decodeDigest at hword
  split at hword
  next hvalid =>
    cases Option.some.inj hword
    exact hvalid
  next => simp at hword

/-- Recovery after an admissible encoding: the encoding, the 74 chain steps that complete the 142
signed positions, the leaf. -/
def otsCost (messageLength : Nat) : Nat :=
  H.cost (40 + (messageLength + 4)) + 74 * stepCost H + H.cost 1336

/-- Recovery spends `otsCost` after an admissible encoding, or the encoding alone on rejection. -/
theorem compressions_otsLeaf (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) (message : HashInput)
    (counter : Counter) (values : ChainIndex → Digest) :
    compressions H f (otsLeaf parameter lay tree leaf message counter values) =
      if (evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values
        : OracleComp HashSpec (Option Digest))).isSome then otsCost H message.length
      else H.cost (40 + (message.length + 4)) := by
  cases henc : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) with
  | none =>
      simp only [otsLeaf, compressions_bind, compressions_encode, evalWithAnswerFn_bind,
        henc, evalWithAnswerFn_pure, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        compressions_pure, Nat.add_zero]
  | some word =>
      have hvalid := encode_valid f parameter lay tree leaf message counter word henc
      simp only [otsLeaf, compressions_bind, compressions_encode, evalWithAnswerFn_bind,
        henc, evalWithAnswerFn_pure, Option.isSome_some, ↓reduceIte,
        compressions_sequenceFin, compressions_recoverChain, compressions_leafHash,
        compressions_pure, Nat.add_zero, ← Finset.sum_mul,
        Completeness.verification_chain_steps word hvalid, otsCost]
      ring

/-- One layer of the walk: the one-time recovery of its 18-byte message, and the fold of its path. -/
def layerCost (lay : Layer) : Nat :=
  otsCost H 18 + layerHeight lay * nodeCost H

attribute [local irreducible] otsLeaf encode sequenceFin chainWalk recoverChain leafHash
  forsRecover forsPublicKey treeFold messageDigest

/-- The walk from the layer `k` steps above the bottom costs the sum of its layers when it accepts,
and at most that sum otherwise. -/
theorem compressions_verifyLayers (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (signature : Signature) :
    ∀ n k (message : HashInput), k + n = numLayers → 0 < n → message.length = 18 →
      (compressions H f (verifyLayers parameter index signature n message) ≤
        ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j)) ∧
      ((evalWithAnswerFn f (verifyLayers parameter index signature n message
          : OracleComp HashSpec (Option Digest))).isSome →
        compressions H f (verifyLayers parameter index signature n message) =
          ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j)) := by
  intro n
  induction n with
  | zero => intro k _ _ hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
      intro k message hkn _ hlen
      have hn : n < numLayers := by omega
      have hlay : (⟨n, hn⟩ : Layer) = layerUp k := by
        apply Fin.ext; simp only [layerUp]; omega
      have hsplit : ∑ j ∈ Finset.Ico k numLayers, layerCost H (layerUp j) =
          layerCost H (layerUp k) +
            ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost H (layerUp j) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) _
      rw [verifyLayers, dite_eq_left hn, hlay, compressions_bind, compressions_otsLeaf]
      simp only [evalWithAnswerFn_bind]
      cases hleaf : evalWithAnswerFn f (otsLeaf parameter (layerUp k) (treeIndexAt index (layerUp k))
          (leafIndexAt index (layerUp k)) message (signature.layers (layerUp k)).counter
          (signature.layers (layerUp k)).chainValues : OracleComp HashSpec (Option Digest)) with
      | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, evalWithAnswerFn_pure,
            compressions_pure, Nat.add_zero, IsEmpty.forall_iff, and_true]
          rw [hsplit, layerCost, otsCost, hlen]
          omega
      | some value =>
          simp only [Option.isSome_some, ↓reduceIte, compressions_bind, compressions_treeFold]
          by_cases hzero : n = 0
          · subst hzero
            have hk : k + 1 = numLayers := by omega
            simp only [↓reduceIte, compressions_pure, evalWithAnswerFn_pure, Option.isSome_some,
              Nat.add_zero, forall_const, evalWithAnswerFn_bind]
            have hrest : ∑ j ∈ Finset.Ico (k + 1) numLayers, layerCost H (layerUp j) = 0 := by
              rw [hk, Finset.Ico_self, Finset.sum_empty]
            rw [hsplit, hrest, layerCost, hlen]
            exact ⟨le_of_eq (by ring), by ring⟩
          · simp only [hzero, ↓reduceIte]
            have hmsg : (rootPayload (evalWithAnswerFn f (treeFold parameter (layerUp k)
                (treeIndexAt index (layerUp k)) (leafIndexAt index (layerUp k))
                (signaturePath signature (layerUp k)) (layerHeight (layerUp k)) value
                  : OracleComp HashSpec Digest))).length = 18 := rootPayload_length _
            obtain ⟨hle, heq⟩ := ih (k + 1) _ (by omega) (Nat.pos_of_ne_zero hzero) hmsg
            rw [hsplit, layerCost, hlen]
            refine ⟨by omega, fun hsome => ?_⟩
            simp only [evalWithAnswerFn_bind] at hsome
            rw [heq hsome]
            ring

/-- The verifier's cost of an accepted signature: the digest calls, the `k` FORS trees, `T_k` of
their roots (`40 + 18 k` bytes), at every layer the encoding of its 18-byte message (62 bytes), the
74 chain steps and the one-time leaf, and one node per level of the hypertree. -/
def verifyCost : Nat :=
  digestCost H + forsTrees * treeCost H + H.cost (40 + 18 * forsTrees) +
    numLayers * (H.cost 62 + 74 * stepCost H + H.cost 1336) + totalHeight * nodeCost H

/-- The cost of every layer of the walk, in closed form. -/
theorem sum_layerCost :
    ∑ j ∈ Finset.Ico 0 numLayers, layerCost H (layerUp j) =
      numLayers * (H.cost 62 + 74 * stepCost H + H.cost 1336) + totalHeight * nodeCost H := by
  have hheights : ∑ j ∈ Finset.Ico 0 numLayers, layerHeight (layerUp j) = totalHeight := by
    rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range (fun j => layerHeight (layerUp j))]
    rw [Function.Bijective.sum_comp layerUp_bijective (fun lay => layerHeight lay), sum_layerHeight]
  simp only [layerCost, otsCost, Finset.sum_add_distrib, ← Finset.sum_mul, hheights,
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.sub_zero]
  ring

attribute [local semireducible] Concrete.verify

/-- The compressions of one verification. -/
def verifyCompressions (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : Nat :=
  compressions H f (Concrete.verify pk message signature : OracleComp HashSpec Bool)

theorem verify_compressions_split (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    verifyCompressions H f pk message signature =
      digestCost H + forsTrees * treeCost H + H.cost (40 + 18 * forsTrees) +
        compressions H f (verifyLayers pk.parameter
          (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
            signature.randomness : OracleComp HashSpec MessageDigest))) signature numLayers
          (rootPayload (evalWithAnswerFn f (forsPublicKey pk.parameter
            (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
              signature.randomness : OracleComp HashSpec MessageDigest)))
            (evalWithAnswerFn f (forsRecover pk.parameter
              (digestIndex (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
                signature.randomness : OracleComp HashSpec MessageDigest)))
              (digestLeaves (evalWithAnswerFn f (messageDigest pk.parameter pk.root message
                signature.randomness : OracleComp HashSpec MessageDigest))) signature.fors
              : OracleComp HashSpec ForsKey)) : OracleComp HashSpec Digest)))) := by
  rw [verifyCompressions, Concrete.verify, compressions_bind, compressions_messageDigest,
    compressions_bind, compressions_forsRecover, compressions_bind, compressions_forsPublicKey,
    compressions_bind]
  split <;> simp only [compressions_pure] <;> ring

/-- **Verification cost.** Every accepted signature costs exactly `verifyCost` compressions of the
hash. -/
theorem verification_compressions (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature)
    (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions H f pk message signature = verifyCost H := by
  rw [verify_compressions_split]
  set digest := evalWithAnswerFn f (messageDigest pk.parameter pk.root message
    signature.randomness : OracleComp HashSpec MessageDigest)
  set key := evalWithAnswerFn f (forsPublicKey pk.parameter (digestIndex digest)
    (evalWithAnswerFn f (forsRecover pk.parameter (digestIndex digest) (digestLeaves digest)
      signature.fors : OracleComp HashSpec ForsKey)) : OracleComp HashSpec Digest)
  have hwalk := compressions_verifyLayers H f pk.parameter (digestIndex digest) signature numLayers 0
    (rootPayload key) (Nat.zero_add _) numLayers_pos (rootPayload_length _)
  simp only [Concrete.verify, evalWithAnswerFn_bind] at haccept
  split at haccept
  next root hroot =>
    rw [hwalk.2 (by rw [hroot]; rfl), sum_layerCost, verifyCost]
    ring
  next => simp at haccept

end FORS.Cost
end

/-! ## Encoding -/
@[expose] public section

/-! Candidate WOTS+C encoding classification and exact small-neighborhood bounds.
The code uses 72 two-bit digits without padding. -/

namespace FORS.Security.EncodingCode

variable [Params]

open TargetSum OracleComp OracleSpec ENNReal
open scoped BigOperators
attribute [local instance] Classical.propDecidable
attribute [local irreducible] Finset.univ

def UnitNeighborAt (reference candidate : Encoding) (lowered : ChainIndex) : Prop :=
  Valid reference ∧ Valid candidate ∧ (candidate lowered).val + 1 = (reference lowered).val ∧
    ∀ index, index ≠ lowered → (reference index).val ≤ (candidate index).val

theorem UnitNeighborAt.ne {reference candidate : Encoding} {lowered : ChainIndex}
    (h : UnitNeighborAt reference candidate lowered) : candidate ≠ reference := by
  intro he
  have hd := h.2.2.1
  rw [he] at hd
  omega

noncomputable def unitNeighbors (reference : Encoding) (lowered : ChainIndex) : Finset Encoding :=
  Finset.univ.filter (fun candidate => UnitNeighborAt reference candidate lowered)

theorem mem_unitNeighbors {reference candidate : Encoding} {lowered : ChainIndex} :
    candidate ∈ unitNeighbors reference lowered ↔ UnitNeighborAt reference candidate lowered := by
  simp only [unitNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def allUnitNeighbors (reference : Encoding) : Finset Encoding :=
  Finset.univ.biUnion (unitNeighbors reference)

theorem mem_allUnitNeighbors {reference candidate : Encoding} :
    candidate ∈ allUnitNeighbors reference ↔ ∃ lowered, UnitNeighborAt reference candidate lowered := by
  simp only [allUnitNeighbors, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_unitNeighbors]

/-- The unit neighbors of a word at one lowered chain. -/
def unitNeighborBound : Nat := numChains - 1

/-- The unit neighbors of a word at any chain. -/
def neighborBound : Nat := numChains * (numChains - 1)

private theorem two_terms_le_sum (f : ChainIndex → Nat) {left right : ChainIndex} (hne : left ≠ right) :
    f left + f right ≤ ∑ index, f index := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ ({left, right} : Finset ChainIndex))
    (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_pair hne] using h

private theorem single_of_sum_one (f : ChainIndex → Nat) (hsum : (∑ index, f index) = 1) :
    ∃ index, f index = 1 ∧ ∀ other, other ≠ index → f other = 0 := by
  have hnonzero : ∃ index, f index ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hz : (∑ index, f index) = 0 := Finset.sum_eq_zero fun index _ => hnone index
    omega
  obtain ⟨index, hi⟩ := hnonzero
  have hle : f index ≤ ∑ other, f other := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ index)
  have hone : f index = 1 := by omega
  refine ⟨index, hone, fun other hne => ?_⟩
  have hpair := two_terms_le_sum f hne
  omega

/-- For the target-sum code a unit neighbor moves exactly one step from the lowered chain to one other chain. -/
private theorem UnitNeighborAt.raised {reference candidate : Encoding} {lowered : ChainIndex}
    (h : UnitNeighborAt reference candidate lowered) :
    ∃ raised, raised ≠ lowered ∧ (reference raised).val + 1 = (candidate raised).val ∧
      ∀ index, index ≠ lowered → index ≠ raised → candidate index = reference index := by
  obtain ⟨hreference, hcandidate, hlow, hup⟩ := h
  have hpoint : ∀ index : ChainIndex,
      ((reference index).val - (candidate index).val) + (candidate index).val =
        ((candidate index).val - (reference index).val) + (reference index).val := fun index => by omega
  have hsum := congrArg (fun f : ChainIndex → Nat => ∑ index, f index) (funext hpoint)
  simp only [Finset.sum_add_distrib] at hsum
  have hback : ∑ index, ((reference index).val - (candidate index).val) = 1 := by
    rw [Finset.sum_eq_single lowered]
    · omega
    · intro index _ hne
      have := hup index hne
      omega
    · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
  change _ + TargetSum.sum candidate = _ + TargetSum.sum reference at hsum
  have hsums : TargetSum.sum candidate = TargetSum.sum reference := hcandidate.trans hreference.symm
  have hforward : ∑ index, ((candidate index).val - (reference index).val) = 1 := by omega
  obtain ⟨raised, hraise, hothers⟩ := single_of_sum_one _ hforward
  refine ⟨raised, fun he => ?_, by omega, fun index hl hr => ?_⟩
  · subst raised
    omega
  · have hdown := hothers index hr
    have hle := hup index hl
    apply Fin.ext
    omega

theorem unitNeighbors_card_le (reference : Encoding) (lowered : ChainIndex) :
    (unitNeighbors reference lowered).card ≤ unitNeighborBound := by
  let chooseRaised : {candidate // UnitNeighborAt reference candidate lowered} → {raised : ChainIndex // raised ≠ lowered} :=
    fun candidate => ⟨candidate.property.raised.choose, candidate.property.raised.choose_spec.1⟩
  have hinj : Function.Injective chooseRaised := by
    intro left right he
    apply Subtype.ext
    have he' : left.property.raised.choose = right.property.raised.choose := congrArg Subtype.val he
    obtain ⟨_, hup, hrest⟩ := left.property.raised.choose_spec
    obtain ⟨_, hup', hrest'⟩ := right.property.raised.choose_spec
    rw [he'] at hup hrest
    funext index
    by_cases hl : index = lowered
    · subst index
      apply Fin.ext
      have := left.property.2.2.1
      have := right.property.2.2.1
      omega
    · by_cases hr : index = right.property.raised.choose
      · subst index
        apply Fin.ext
        omega
      · exact (hrest index hl hr).trans (hrest' index hl hr).symm
  have hcard := Fintype.card_le_of_injective chooseRaised hinj
  rw [Fintype.card_subtype, Fintype.card_subtype] at hcard
  have hr : (Finset.univ.filter fun raised : ChainIndex => raised ≠ lowered) = Finset.univ.erase lowered := by
    ext raised
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  rw [hr, Finset.card_erase_of_mem (Finset.mem_univ lowered), Finset.card_univ, Fintype.card_fin] at hcard
  rw [unitNeighborBound]
  simpa only [unitNeighbors] using hcard

theorem allUnitNeighbors_card_le (reference : Encoding) : (allUnitNeighbors reference).card ≤ neighborBound := by
  calc
    _ ≤ ∑ lowered : ChainIndex, (unitNeighbors reference lowered).card := Finset.card_biUnion_le
    _ ≤ ∑ _lowered : ChainIndex, unitNeighborBound :=
      Finset.sum_le_sum fun lowered _ => unitNeighbors_card_le reference lowered
    _ = neighborBound := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, neighborBound,
        unitNeighborBound]

/-! ### Values, for the closing arithmetic only -/

theorem unitNeighborBound_eq : unitNeighborBound = 71 := by
  rw [unitNeighborBound]
  rfl

theorem neighborBound_eq : neighborBound = 5112 := by
  rw [neighborBound]
  rfl

/-- The chain steps an adversary must invert to turn `reference` into `candidate`. -/
def backwardWeight (reference candidate : Encoding) : Nat :=
  ∑ index : ChainIndex, ((reference index).val - (candidate index).val)

theorem unitNeighbor_of_backwardWeight_one {reference candidate : Encoding}
    (hreference : Valid reference) (hcandidate : Valid candidate) (hweight : backwardWeight reference candidate = 1) :
    ∃ lowered, UnitNeighborAt reference candidate lowered := by
  obtain ⟨lowered, hlower, hothers⟩ := single_of_sum_one (fun index => (reference index).val - (candidate index).val) hweight
  refine ⟨lowered, hreference, hcandidate, ?_, fun index hne => ?_⟩
  · omega
  · have hdown := hothers index hne
    omega

theorem eq_of_backwardWeight_zero {reference candidate : Encoding}
    (hreference : Valid reference) (hcandidate : Valid candidate) (hweight : backwardWeight reference candidate = 0) :
    reference = candidate := by
  apply Completeness.encoding_antichain hreference hcandidate
  intro index
  have hle : (reference index).val - (candidate index).val ≤ backwardWeight reference candidate := by
    unfold backwardWeight
    exact Finset.single_le_sum (f := fun index : ChainIndex => (reference index).val - (candidate index).val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ index)
  omega

theorem backwardWeight_two_witness {reference candidate : Encoding} (hweight : 2 ≤ backwardWeight reference candidate) :
    (∃ index, (candidate index).val + 2 ≤ (reference index).val) ∨
      ∃ left right, left ≠ right ∧ (candidate left).val < (reference left).val ∧ (candidate right).val < (reference right).val := by
  by_cases hlarge : ∃ index, (candidate index).val + 2 ≤ (reference index).val
  · exact Or.inl hlarge
  have hnonzero : ∃ index, (candidate index).val < (reference index).val := by
    by_contra hnone
    push Not at hnone
    have hz : backwardWeight reference candidate = 0 := by
      apply Finset.sum_eq_zero
      intro index _
      exact Nat.sub_eq_zero_of_le (hnone index)
    omega
  obtain ⟨left, hl⟩ := hnonzero
  by_cases hother : ∃ right, left ≠ right ∧ (candidate right).val < (reference right).val
  · obtain ⟨right, hne, hr⟩ := hother
    exact Or.inr ⟨left, right, hne, hl, hr⟩
  · have hzero : ∀ index, index ≠ left → (reference index).val - (candidate index).val = 0 := by
      intro index hne
      have hn : ¬(candidate index).val < (reference index).val := fun hi => hother ⟨index, hne.symm, hi⟩
      omega
    have hsum : backwardWeight reference candidate = (reference left).val - (candidate left).val := by
      apply Finset.sum_eq_single left
      · intro index _ hne
        exact hzero index hne
      · simp only [Finset.mem_univ, not_true_eq_false, false_implies]
    have hn := not_exists.mp hlarge left
    omega

/-- Two valid words are equal, unit neighbors, or apart by two backward steps on one chain or one step on each of two chains. -/
theorem valid_encoding_classification {reference candidate : Encoding} (hreference : Valid reference) (hcandidate : Valid candidate) :
    reference = candidate ∨ (∃ lowered, UnitNeighborAt reference candidate lowered) ∨
      (∃ index, (candidate index).val + 2 ≤ (reference index).val) ∨
      ∃ left right, left ≠ right ∧ (candidate left).val < (reference left).val ∧ (candidate right).val < (reference right).val := by
  by_cases hzero : backwardWeight reference candidate = 0
  · exact Or.inl (eq_of_backwardWeight_zero hreference hcandidate hzero)
  by_cases hone : backwardWeight reference candidate = 1
  · exact Or.inr (Or.inl (unitNeighbor_of_backwardWeight_one hreference hcandidate hone))
  exact Or.inr (Or.inr (backwardWeight_two_witness (by omega)))

/-- All 144 digest bits occur in the candidate's 72 two-bit digits, in `base_2b` order. -/
theorem digestEncoding_injective : Function.Injective digestEncoding := by
  intro left right hencoding
  apply BitVec.eq_of_getLsbD_eq
  intro bit hbit
  have hbound : bit < 144 := hbit
  let index : ChainIndex := ⟨Completeness.digitSlot (bit / 2), by unfold Completeness.digitSlot; change _ < 72; omega⟩
  have hdigit : left.extractLsb' (digitOffset index) 2 = right.extractLsb' (digitOffset index) 2 := by
    apply BitVec.eq_of_toNat_eq
    exact congrArg Fin.val (congrFun hencoding index)
  have hbits := congrArg (fun digit : BitVec 2 => digit.getLsbD (bit % 2)) hdigit
  have hmod : bit % 2 < 2 := by omega
  have hoffset : digitOffset index + bit % 2 = bit := by
    change 8 * (Completeness.digitSlot (bit / 2) / 4) + 6 - winternitzBits * (Completeness.digitSlot (bit / 2) % 4) +
      bit % 2 = bit
    unfold Completeness.digitSlot winternitzBits
    omega
  simpa only [BitVec.getLsbD_extractLsb', hmod, decide_true, Bool.true_and,
    hoffset] using hbits

theorem decode_valid {digest : Digest} {word : Encoding}
    (hdecode : decodeDigest digest = some word) : Valid word := by
  unfold decodeDigest at hdecode
  split at hdecode
  · rename_i hvalid
    exact Option.some.inj hdecode ▸ hvalid
  · simp at hdecode

/-- A valid codeword has a unique digest preimage; the candidate has no padding bits. -/
theorem decode_some_injective {left right : Digest} {word : Encoding}
    (hleft : decodeDigest left = some word) (hright : decodeDigest right = some word) :
    left = right := by
  unfold decodeDigest at hleft hright
  split at hleft <;> split at hright
  · exact digestEncoding_injective ((Option.some.inj hleft).trans (Option.some.inj hright).symm)
  all_goals simp at hleft hright

/-- Digests decoding into a prescribed finite set of words. -/
noncomputable def decodingDigests (words : Finset Encoding) : Finset Digest :=
  Finset.univ.filter fun digest => ∃ word ∈ words, decodeDigest digest = some word

theorem mem_decodingDigests {words : Finset Encoding} {digest : Digest} :
    digest ∈ decodingDigests words ↔ ∃ word ∈ words, decodeDigest digest = some word := by
  simp only [decodingDigests, Finset.mem_filter, Finset.mem_univ, true_and]

theorem decodingDigests_card_le (words : Finset Encoding) :
    (decodingDigests words).card ≤ words.card := by
  apply Finset.card_le_card_of_injOn (fun digest => (decodeDigest digest).getD (fun _ => ⟨0, by decide⟩))
  · intro digest hd
    obtain ⟨word, hw, hdecode⟩ := mem_decodingDigests.mp hd
    simpa only [hdecode, Option.getD_some, Finset.mem_coe] using hw
  · intro left hl right hr he
    obtain ⟨leftWord, _, hleft⟩ := mem_decodingDigests.mp hl
    obtain ⟨rightWord, _, hright⟩ := mem_decodingDigests.mp hr
    simp only [hleft, hright, Option.getD_some] at he
    exact decode_some_injective hleft (by rw [he]; exact hright)

end FORS.Security.EncodingCode
end

/-! ## Tree -/
@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-!
Deterministic Merkle extraction, by a first-divergence argument.
Two paths reaching the same root either agree, cross into the other path's sibling, or make a
different queried input hit a canonical node value. Crossing is essential above a kept subtree,
where the sibling may be a surrogate rather than the root of a constructed subtree.
-/

open OracleComp OracleSpec

namespace FORS.Security

variable [Params]
open Concrete

/-- Inputs on the actual deterministic execution path selected by `f`. -/
def queriedInputs {α : Type} (f : QueryImpl HashSpec Id) (oa : OracleComp HashSpec α) :
    List HashInput :=
  ((simulateQ f.withLogging oa).run).2.map Sigma.fst

@[simp] theorem queriedInputs_pure {α : Type} (f : QueryImpl HashSpec Id) (x : α) :
    queriedInputs f (pure x) = [] := rfl

@[simp] theorem queriedInputs_query_bind {α : Type} (f : QueryImpl HashSpec Id)
    (input : HashInput) (next : HashOutput → OracleComp HashSpec α) :
    queriedInputs f (liftM (HashSpec.query input) >>= next) =
      input :: queriedInputs f (next (f input)) := by
  simp [queriedInputs]
  rfl

@[simp] theorem queriedInputs_query (f : QueryImpl HashSpec Id) (input : HashInput) :
    queriedInputs f (liftM (HashSpec.query input) : OracleComp HashSpec HashOutput) = [input] := by
  have h := queriedInputs_query_bind f input pure
  rwa [bind_pure, queriedInputs_pure] at h

theorem queriedInputs_bind {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β) :
    queriedInputs f (oa >>= next) =
      queriedInputs f oa ++ queriedInputs f (next (evalWithAnswerFn f oa)) := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind input rest ih =>
      rw [bind_assoc, queriedInputs_query_bind, queriedInputs_query_bind, ih,
        evalWithAnswerFn_bind,
        show evalWithAnswerFn f (liftM (HashSpec.query input)) = f input from
          simulateQ_spec_query f input, List.cons_append]

@[simp] theorem queriedInputs_tweakableHash (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (domain : HashDomain) (payload : HashInput) :
    queriedInputs f (tweakableHash parameter domain payload : OracleComp HashSpec Digest) =
      [tweakableHashInput parameter domain payload] := by
  change queriedInputs f (liftM (HashSpec.query (tweakableHashInput parameter domain payload)) >>=
    fun answer => pure (truncateHash answer)) = _
  rw [queriedInputs_query_bind, queriedInputs_pure]

theorem nodePayload_injective {left right left' right' : Digest}
    (h : nodePayload left right = nodePayload left' right') : left = left' ∧ right = right' := by
  obtain ⟨hl, hr⟩ := List.append_inj h (by simp [valueBytes_length])
  exact ⟨valueBytes_injective hl, valueBytes_injective hr⟩

theorem flatMap_ofFn_injective {α β : Type} (g : α → List β) (len : Nat)
    (hlen : ∀ a, (g a).length = len) (hinj : ∀ a b, g a = g b → a = b) :
    ∀ {n : Nat} {f f' : Fin n → α},
      (List.ofFn f).flatMap g = (List.ofFn f').flatMap g → f = f' := by
  intro n
  induction n with
  | zero => intro f f' _; funext i; exact i.elim0
  | succ n ih =>
      intro f f' h
      simp only [List.ofFn_succ, List.flatMap_cons] at h
      obtain ⟨hhead, htail⟩ := List.append_inj h (by rw [hlen, hlen])
      have hzero := hinj _ _ hhead
      have hsucc := ih htail
      funext i
      cases i using Fin.cases with
      | zero => exact hzero
      | succ j => exact congrFun hsucc j

theorem rootsPayload_injective {roots roots' : ForsKey}
    (h : rootsPayload roots = rootsPayload roots') : roots = roots' :=
  flatMap_ofFn_injective valueBytes 18 valueBytes_length
    (fun _ _ hroot => valueBytes_injective hroot) h

def orderedPayload (bit : Bool) (current sibling : Digest) : HashInput :=
  if bit then nodePayload sibling current else nodePayload current sibling

theorem orderedPayload_injective (bit : Bool) {current sibling current' sibling' : Digest}
    (h : orderedPayload bit current sibling = orderedPayload bit current' sibling') :
    current = current' ∧ sibling = sibling' := by
  cases bit with
  | false => exact nodePayload_injective h
  | true => exact (nodePayload_injective h).symm

theorem orderedPayload_cross {bit bit' : Bool} (hne : bit ≠ bit')
    {current sibling current' sibling' : Digest}
    (h : orderedPayload bit current sibling = orderedPayload bit' current' sibling') :
    current = sibling' ∧ sibling = current' := by
  cases bit <;> cases bit' <;> simp only [ne_eq, not_true_eq_false] at hne
  · exact nodePayload_injective h
  · exact (nodePayload_injective h).symm

/-- The shared binary fold used by the XMSS tree and each FORS tree. -/
def merkleFold (parameter : PublicParameter) (domain : Nat → Nat → HashDomain)
    (index : Nat) (path : Nat → Digest) : Nat → Digest → OracleComp HashSpec Digest
  | 0, value => pure value
  | levels + 1, value => do
      let current ← merkleFold parameter domain index path levels value
      tweakableHash parameter (domain (levels + 1) (index / 2 ^ (levels + 1)))
        (orderedPayload (index.testBit levels) current (path levels))

def merkleValue (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index : Nat) (path : Nat → Digest)
    (value : Digest) (levels : Nat) : Digest :=
  evalWithAnswerFn f (merkleFold parameter domain index path levels value)

def merkleInput (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index : Nat) (path : Nat → Digest)
    (value : Digest) (level : Nat) : HashInput :=
  tweakableHashInput parameter (domain (level + 1) (index / 2 ^ (level + 1)))
    (orderedPayload (index.testBit level)
      (merkleValue f parameter domain index path value level) (path level))

theorem merkleValue_succ (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index : Nat) (path : Nat → Digest)
    (value : Digest) (level : Nat) :
    merkleValue f parameter domain index path value (level + 1) =
      truncateHash (f (merkleInput f parameter domain index path value level)) := by
  simp only [merkleValue, merkleFold, evalWithAnswerFn_bind, Completeness.eval_tweakableHash]
  rfl

theorem merkleInput_mem (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index : Nat) (path : Nat → Digest) (value : Digest)
    (levels level : Nat) (hlevel : level < levels) :
    merkleInput f parameter domain index path value level ∈
      queriedInputs f (merkleFold parameter domain index path levels value) := by
  induction levels with
  | zero => omega
  | succ levels ih =>
      rw [merkleFold, queriedInputs_bind, queriedInputs_tweakableHash, List.mem_append]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlevel with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr (by simp only [List.mem_singleton]; rfl)

theorem merkleFold_treeFold (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (path : Nat → Digest) (levels : Nat) (value : Digest) :
    merkleFold parameter (fun level index => .node lay tree level index) leaf.val path levels value =
      (treeFold parameter lay tree leaf path levels value : OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      rw [merkleFold, treeFold, ih]
      apply bind_congr
      intro current
      cases leaf.val.testBit levels <;> rfl

theorem quotient_eq_of_parent_bit_eq (index reference level : Nat)
    (hparent : index / 2 ^ (level + 1) = reference / 2 ^ (level + 1))
    (hbit : index.testBit level = reference.testBit level) :
    index / 2 ^ level = reference / 2 ^ level := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hparent
  have hbit' : (index / 2 ^ level).testBit 0 = (reference / 2 ^ level).testBit 0 := by
    have hx : (index / 2 ^ level).testBit 0 = index.testBit level := by
      simpa only [Nat.zero_add] using (Nat.testBit_add index 0 level).symm
    have hy : (reference / 2 ^ level).testBit 0 = reference.testBit level := by
      simpa only [Nat.zero_add] using (Nat.testBit_add reference 0 level).symm
    rw [hx, hy]
    exact hbit
  have hmod : index / 2 ^ level % 2 = reference / 2 ^ level % 2 := by
    cases hi : (index / 2 ^ level).testBit 0 with
    | false =>
        have hr : (reference / 2 ^ level).testBit 0 = false := hbit'.symm.trans hi
        rw [Nat.mod_two_eq_zero_iff_testBit_zero.mpr hi,
          Nat.mod_two_eq_zero_iff_testBit_zero.mpr hr]
    | true =>
        have hr : (reference / 2 ^ level).testBit 0 = true := hbit'.symm.trans hi
        rw [Nat.mod_two_eq_one_iff_testBit_zero.mpr hi,
          Nat.mod_two_eq_one_iff_testBit_zero.mpr hr]
  omega

/-- A different input at the same node address hits the reference value at that address. -/
def MerkleMatch (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index reference : Nat) (path referencePath : Nat → Digest)
    (value referenceValue : Digest) (level : Nat) : Prop :=
  index / 2 ^ (level + 1) = reference / 2 ^ (level + 1) ∧
  merkleInput f parameter domain index path value level ≠
    merkleInput f parameter domain reference referencePath referenceValue level ∧
  truncateHash (f (merkleInput f parameter domain index path value level)) =
    merkleValue f parameter domain reference referencePath referenceValue (level + 1)

/-- At the first branch separating two paths, the candidate recovers the reference sibling. -/
def MerkleCrossing (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index reference : Nat) (path referencePath : Nat → Digest)
    (value : Digest) (level : Nat) : Prop :=
  index / 2 ^ (level + 1) = reference / 2 ^ (level + 1) ∧
  index.testBit level ≠ reference.testBit level ∧
  merkleValue f parameter domain index path value level = referencePath level

/-- Backwards extraction without a collision-freeness assumption. Every exceptional node
input lies on the concrete fold's actual query path by `merkleInput_mem`. -/
theorem merkleFold_classification (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index reference : Nat) (path referencePath : Nat → Digest)
    (value referenceValue : Digest) :
    ∀ levels,
      index / 2 ^ levels = reference / 2 ^ levels →
      merkleValue f parameter domain index path value levels =
        merkleValue f parameter domain reference referencePath referenceValue levels →
      (index = reference ∧ value = referenceValue ∧
        ∀ level, level < levels → path level = referencePath level) ∨
      (∃ level, level < levels ∧
        MerkleCrossing f parameter domain index reference path referencePath value level) ∨
      (∃ level, level < levels ∧
        MerkleMatch f parameter domain index reference path referencePath value referenceValue level) := by
  intro levels
  induction levels with
  | zero =>
      intro hparent hfold
      exact Or.inl ⟨by simpa using hparent, hfold, fun _ h => by omega⟩
  | succ levels ih =>
      intro hparent hfold
      by_cases hinput : merkleInput f parameter domain index path value levels =
          merkleInput f parameter domain reference referencePath referenceValue levels
      · have hpayload : orderedPayload (index.testBit levels)
            (merkleValue f parameter domain index path value levels) (path levels) =
          orderedPayload (reference.testBit levels)
            (merkleValue f parameter domain reference referencePath referenceValue levels)
            (referencePath levels) := by
          unfold merkleInput at hinput
          rw [hparent] at hinput
          exact List.append_cancel_left hinput
        by_cases hbit : index.testBit levels = reference.testBit levels
        · rw [hbit] at hpayload
          obtain ⟨hvalue, hpath⟩ := orderedPayload_injective _ hpayload
          rcases ih (quotient_eq_of_parent_bit_eq _ _ _ hparent hbit) hvalue with
            ⟨hindex, hstart, hpaths⟩ | ⟨level, hlevel, hcross⟩ | ⟨level, hlevel, hmatch⟩
          · refine Or.inl ⟨hindex, hstart, fun level hlevel => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlevel with hlt | rfl
            · exact hpaths level hlt
            · exact hpath
          · exact Or.inr (Or.inl ⟨level, Nat.lt_succ_of_lt hlevel, hcross⟩)
          · exact Or.inr (Or.inr ⟨level, Nat.lt_succ_of_lt hlevel, hmatch⟩)
        · exact Or.inr (Or.inl ⟨levels, Nat.lt_succ_self _, hparent, hbit,
            (orderedPayload_cross hbit hpayload).1⟩)
      · refine Or.inr (Or.inr ⟨levels, Nat.lt_succ_self _, hparent, hinput, ?_⟩)
        rwa [← merkleValue_succ]

theorem merkleFold_same_index (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (domain : Nat → Nat → HashDomain) (index : Nat) (path referencePath : Nat → Digest)
    (value referenceValue : Digest) (levels : Nat)
    (hfold : merkleValue f parameter domain index path value levels =
      merkleValue f parameter domain index referencePath referenceValue levels) :
    (value = referenceValue ∧ ∀ level, level < levels → path level = referencePath level) ∨
    ∃ level, level < levels ∧
      MerkleMatch f parameter domain index index path referencePath value referenceValue level := by
  rcases merkleFold_classification f parameter domain index index path referencePath value
      referenceValue levels rfl hfold with hgood | ⟨level, _, _, hbit, _⟩ | hmatch
  · exact Or.inl hgood.2
  · exact False.elim (hbit rfl)
  · exact Or.inr hmatch

theorem quotient_eq_above {index reference lower upper : Nat} (hlevels : lower ≤ upper)
    (hquotient : index / 2 ^ lower = reference / 2 ^ lower) :
    index / 2 ^ upper = reference / 2 ^ upper := by
  have hsplit : upper = lower + (upper - lower) := (Nat.add_sub_of_le hlevels).symm
  rw [hsplit, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hquotient]

/-- The actual authentication path of a retained leaf, extended by zero beyond its height. -/
def canonicalTreePath (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (leaf : LeafIndex) (level : Nat) : Digest :=
  if hlevel : level < layerHeight lay then
    evalWithAnswerFn f (Seeded.treePath parameter lay tree seed leaf :
      OracleComp HashSpec (Fin (layerHeight lay) → Digest)) ⟨level, hlevel⟩
  else 0

theorem canonicalTreePath_surrogate (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (leaf : LeafIndex) (level : Nat)
    (hlow : keptHeight lay ≤ level) (hhigh : level < layerHeight lay) :
    canonicalTreePath f parameter lay tree seed leaf level =
      evalWithAnswerFn f (Seeded.surrogate parameter seed level : OracleComp HashSpec Digest) := by
  rw [canonicalTreePath, dite_eq_left hhigh, Completeness.eval_treePath,
    ite_eq_right (Nat.not_lt.mpr hlow)]

theorem canonicalTreePath_root (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (leaf : LeafIndex)
    (hkept : Kept parameter lay leaf) :
    merkleValue f parameter (fun level index => .node lay tree level index) leaf.val
      (canonicalTreePath f parameter lay tree seed leaf)
      (Completeness.node f parameter lay tree seed 0 leaf.val) (layerHeight lay) =
        evalWithAnswerFn f (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest) := by
  rw [merkleValue, merkleFold_treeFold]
  apply Completeness.eval_treeFold_pruned_path f parameter lay tree seed leaf hkept
  intro level hlevel
  exact dite_eq_left hlevel

/-- A concrete query below a surrogate's level produces that surrogate. Unlike `MerkleMatch`,
the target has no honest node-domain preimage: the key generated it by seed derivation. -/
def SurrogatePreimage (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (seed : MasterSeed) (leaf : LeafIndex)
    (path : Nat → Digest) (value : Digest) (level : Nat) : Prop :=
  keptHeight lay ≤ level ∧ 0 < level ∧
  truncateHash (f (merkleInput f parameter (fun height index => .node lay tree height index)
    leaf.val path value (level - 1))) =
      evalWithAnswerFn f (Seeded.surrogate parameter seed level : OracleComp HashSpec Digest)

/-- Within the retained subtree the only alternatives are the exact canonical opening or a
different queried input producing a canonical node value. -/
theorem inside_subtree_treeFold_witness (f : QueryImpl HashSpec Id)
    (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (seed : MasterSeed)
    (leaf : LeafIndex) (path : Nat → Digest) (value : Digest) (hkept : Kept parameter lay leaf)
    (hfold : evalWithAnswerFn f (treeFold parameter lay tree leaf path (layerHeight lay) value :
      OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.treeRoot parameter lay tree seed : OracleComp HashSpec Digest)) :
    (value = Completeness.node f parameter lay tree seed 0 leaf.val ∧
      ∀ level, level < layerHeight lay → path level = canonicalTreePath f parameter lay tree seed leaf level) ∨
    ∃ level, level < layerHeight lay ∧
      MerkleMatch f parameter (fun height index => .node lay tree height index)
        leaf.val leaf.val path (canonicalTreePath f parameter lay tree seed leaf)
        value (Completeness.node f parameter lay tree seed 0 leaf.val) level := by
  apply merkleFold_same_index
  rw [canonicalTreePath_root f parameter lay tree seed leaf hkept,
    merkleValue, merkleFold_treeFold]
  exact hfold

end FORS.Security
end

/-! ## Chain -/
@[expose] public section

/-! Chain divergence and prefix-inversion contacts on the actual verifier query trace.
No hash-injectivity assumption is used. -/

open OracleComp OracleSpec

namespace FORS.Security

variable [Params]
open Concrete

theorem queriedInputs_mono_bind_left {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β)
    {input : HashInput} (hinput : input ∈ queriedInputs f oa) :
    input ∈ queriedInputs f (oa >>= next) := by
  rw [queriedInputs_bind]
  exact List.mem_append_left _ hinput

theorem queriedInputs_mono_bind_right {α β : Type} (f : QueryImpl HashSpec Id)
    (oa : OracleComp HashSpec α) (next : α → OracleComp HashSpec β)
    {input : HashInput} (hinput : input ∈ queriedInputs f (next (evalWithAnswerFn f oa))) :
    input ∈ queriedInputs f (oa >>= next) := by
  rw [queriedInputs_bind]
  exact List.mem_append_right _ hinput

theorem queriedInputs_sequenceFin_component {α : Type} {n : Nat}
    (f : QueryImpl HashSpec Id) (computation : Fin n → OracleComp HashSpec α)
    (index : Fin n) {input : HashInput} (hinput : input ∈ queriedInputs f (computation index)) :
    input ∈ queriedInputs f (sequenceFin computation) := by
  induction n with
  | zero => exact index.elim0
  | succ n ih =>
      cases index using Fin.cases with
      | zero =>
          rw [sequenceFin]
          exact queriedInputs_mono_bind_left f (computation 0) _ hinput
      | succ index =>
          rw [sequenceFin]
          apply queriedInputs_mono_bind_right f (computation 0)
          apply queriedInputs_mono_bind_left
          exact ih (fun index : Fin n => computation index.succ) index hinput

/-- A trace contains all queries of a fixed-function execution. -/
def ContainsRun {α : Type} (f : QueryImpl HashSpec Id) (trace : List HashInput)
    (oa : OracleComp HashSpec α) : Prop := ∀ input ∈ queriedInputs f oa, input ∈ trace

theorem ContainsRun.bind_left {α β : Type} {f : QueryImpl HashSpec Id} {trace : List HashInput}
    {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : ContainsRun f trace (oa >>= next)) : ContainsRun f trace oa :=
  fun _ hi => h _ (queriedInputs_mono_bind_left f oa next hi)

theorem ContainsRun.bind_right {α β : Type} {f : QueryImpl HashSpec Id} {trace : List HashInput}
    {oa : OracleComp HashSpec α} {next : α → OracleComp HashSpec β}
    (h : ContainsRun f trace (oa >>= next)) :
    ContainsRun f trace (next (evalWithAnswerFn f oa)) :=
  fun _ hi => h _ (queriedInputs_mono_bind_right f oa next hi)

theorem ContainsRun.sequenceFin_component {α : Type} {n : Nat} {f : QueryImpl HashSpec Id}
    {trace : List HashInput} (computation : Fin n → OracleComp HashSpec α)
    (h : ContainsRun f trace (sequenceFin computation)) (index : Fin n) :
    ContainsRun f trace (computation index) :=
  fun _ hi => h _ (queriedInputs_sequenceFin_component f computation index hi)

namespace Chain
open Concrete

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
  (leaf : LeafIndex) (chainIdx : ChainIndex) (secret : Digest)

/-- The honest chain value at a position. -/
def honestChain (position : Nat) : Digest :=
  evalWithAnswerFn f (chainWalk parameter lay tree leaf chainIdx 0 position secret)

/-- What the walk has reached after `steps` steps from `start`. -/
def walkValue (start : Nat) (value : Digest) (steps : Nat) : Digest :=
  evalWithAnswerFn f (chainWalk parameter lay tree leaf chainIdx start steps value)

theorem honestChain_succ (position : Nat) (hposition : position < chainLength - 1) :
    honestChain f parameter lay tree leaf chainIdx secret (position + 1)
      = truncateHash (f (tweakableHashInput parameter
          (.chain lay tree leaf chainIdx ⟨position, hposition⟩)
          (valueBytes (honestChain f parameter lay tree leaf chainIdx secret position)))) := by
  simp only [honestChain, chainWalk, evalWithAnswerFn_bind, Nat.zero_add, dite_eq_left hposition,
    Completeness.eval_tweakableHash]

theorem walkValue_succ (start : Nat) (value : Digest) (steps : Nat)
    (hrange : start + steps < chainLength - 1) :
    walkValue f parameter lay tree leaf chainIdx start value (steps + 1)
      = truncateHash (f (tweakableHashInput parameter
          (.chain lay tree leaf chainIdx ⟨start + steps, hrange⟩)
          (valueBytes (walkValue f parameter lay tree leaf chainIdx start value steps)))) := by
  simp only [walkValue, chainWalk, evalWithAnswerFn_bind, dite_eq_left hrange, Completeness.eval_tweakableHash]

/-- A hit at a chain step: something other than the honest value at `position` hashing to the honest
value at `position + 1`. -/
def ChainHit (position : Nat) (hposition : position < chainLength - 1) (payload : Digest) : Prop :=
  payload ≠ honestChain f parameter lay tree leaf chainIdx secret position
    ∧ truncateHash (f (tweakableHashInput parameter
        (.chain lay tree leaf chainIdx ⟨position, hposition⟩) (valueBytes payload)))
      = honestChain f parameter lay tree leaf chainIdx secret (position + 1)

theorem chainWalk_extract_above (start : Nat) (value : Digest) (steps cutoff : Nat)
    (hrange : start + steps ≤ chainLength - 1) (hcutoff : cutoff ≤ steps)
    (hwalk : walkValue f parameter lay tree leaf chainIdx start value steps
      = honestChain f parameter lay tree leaf chainIdx secret (start + steps)) :
    walkValue f parameter lay tree leaf chainIdx start value cutoff
        = honestChain f parameter lay tree leaf chainIdx secret (start + cutoff)
      ∨ ∃ (offset : Nat) (hoffset : start + offset < chainLength - 1),
          cutoff ≤ offset ∧ offset < steps ∧
          ChainHit f parameter lay tree leaf chainIdx secret (start + offset) hoffset
            (walkValue f parameter lay tree leaf chainIdx start value offset) := by
  induction steps with
  | zero =>
      have : cutoff = 0 := by omega
      subst cutoff
      exact Or.inl hwalk
  | succ steps ih =>
      by_cases heq : cutoff = steps + 1
      · subst cutoff
        exact Or.inl hwalk
      have hlt : start + steps < chainLength - 1 := by omega
      by_cases hagree : walkValue f parameter lay tree leaf chainIdx start value steps
          = honestChain f parameter lay tree leaf chainIdx secret (start + steps)
      · rcases ih (by omega) (by omega) hagree with hvalue | ⟨offset, hoffset, hcut, ho, hhit⟩
        · exact Or.inl hvalue
        · exact Or.inr ⟨offset, hoffset, hcut, by omega, hhit⟩
      · refine Or.inr ⟨steps, hlt, by omega, by omega, hagree, ?_⟩
        rw [← walkValue_succ f parameter lay tree leaf chainIdx start value steps hlt, hwalk,
          show start + (steps + 1) = start + steps + 1 by omega]

theorem chainWalk_query_mem (lay : Layer) (tree : TreeIndex) (leafIdx : LeafIndex)
    (chainIdx : ChainIndex) (start steps : Nat) (value : Digest) (offset : Nat)
    (hoffset : offset < steps) (hrange : start + offset < chainLength - 1) :
    tweakableHashInput parameter (.chain lay tree leafIdx chainIdx ⟨start + offset, hrange⟩)
        (valueBytes (walkValue f parameter lay tree leafIdx chainIdx start value offset))
      ∈ queriedInputs f (chainWalk parameter lay tree leafIdx chainIdx start steps value) := by
  induction steps generalizing offset with
  | zero => omega
  | succ steps ih =>
      rw [chainWalk]
      split_ifs with hstep
      · rw [queriedInputs_bind]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hoffset with hlt | heq
        · exact List.mem_append_left _ (ih offset hlt hrange)
        · subst offset
          apply List.mem_append_right _
          simp only [walkValue, queriedInputs_tweakableHash, List.mem_singleton]
      · rw [queriedInputs_bind]
        apply List.mem_append_left
        exact ih offset (by omega) hrange

/-- A different predecessor queried at or above the published chain position. -/
def ForwardMatch (reference : Digit) (trace : List HashInput) : Prop :=
  ∃ (step : ChainStep) (payload : Digest), reference.val ≤ step.val ∧
    tweakableHashInput parameter (.chain lay tree leaf chainIdx step) (valueBytes payload) ∈ trace ∧
    ChainHit f parameter lay tree leaf chainIdx secret step.val step.isLt payload

/-- One queried edge immediately below a published chain position reaches that frontier. -/
def Contact (reference : Digit) (frontier : Digest) (trace : List HashInput) : Prop :=
  ∃ (step : ChainStep) (payload : Digest), step.val + 1 = reference.val ∧
    tweakableHashInput parameter (.chain lay tree leaf chainIdx step) (valueBytes payload) ∈ trace ∧
    truncateHash (f (tweakableHashInput parameter (.chain lay tree leaf chainIdx step)
      (valueBytes payload))) = frontier

/-- Two consecutive queried edges below a published position reach its frontier. -/
def TwoEdge (reference : Digit) (frontier : Digest) (trace : List HashInput) : Prop :=
  ∃ (first second : ChainStep) (payload middle : Digest),
    first.val + 1 = second.val ∧ second.val + 1 = reference.val ∧
    tweakableHashInput parameter (.chain lay tree leaf chainIdx first) (valueBytes payload) ∈ trace ∧
    tweakableHashInput parameter (.chain lay tree leaf chainIdx second) (valueBytes middle) ∈ trace ∧
    truncateHash (f (tweakableHashInput parameter (.chain lay tree leaf chainIdx first)
      (valueBytes payload))) = middle ∧
    truncateHash (f (tweakableHashInput parameter (.chain lay tree leaf chainIdx second)
      (valueBytes middle))) = frontier

attribute [local irreducible] chainWalk

/-- Without a forward distinct-input hit, endpoint agreement propagates back to every position
at or above the published frontier. -/
theorem recover_canonical_above (reference digit : Digit) (value : Digest) (trace : List HashInput)
    (cutoff : Nat) (hcut : cutoff ≤ chainLength - 1 - digit.val)
    (habove : reference.val ≤ digit.val + cutoff)
    (hendpoint : evalWithAnswerFn f (recoverChain parameter lay tree leaf chainIdx digit value)
      = honestChain f parameter lay tree leaf chainIdx secret (chainLength - 1))
    (hrun : ContainsRun f trace (recoverChain parameter lay tree leaf chainIdx digit value))
    (hforward : ¬ForwardMatch f parameter lay tree leaf chainIdx secret reference trace) :
    walkValue f parameter lay tree leaf chainIdx digit.val value cutoff =
      honestChain f parameter lay tree leaf chainIdx secret (digit.val + cutoff) := by
  have hd : digit.val ≤ chainLength - 1 := Nat.le_pred_of_lt digit.isLt
  have hwalk : walkValue f parameter lay tree leaf chainIdx digit.val value
      (chainLength - 1 - digit.val) = honestChain f parameter lay tree leaf chainIdx secret
        (digit.val + (chainLength - 1 - digit.val)) := by
    simpa only [walkValue, recoverChain, Nat.add_sub_of_le hd] using hendpoint
  rcases chainWalk_extract_above f parameter lay tree leaf chainIdx secret digit.val value
      (chainLength - 1 - digit.val) cutoff (by omega) hcut hwalk with h | ⟨offset, ho, hc, hs, hh⟩
  · exact h
  · exact False.elim (hforward ⟨⟨digit.val + offset, ho⟩, _, by dsimp; omega,
      hrun _ (chainWalk_query_mem f parameter lay tree leaf chainIdx digit.val
        (chainLength - 1 - digit.val) value offset hs ho), hh⟩)

theorem recover_frontier (reference digit : Digit) (value : Digest) (trace : List HashInput)
    (hbelow : digit.val ≤ reference.val)
    (hendpoint : evalWithAnswerFn f (recoverChain parameter lay tree leaf chainIdx digit value)
      = honestChain f parameter lay tree leaf chainIdx secret (chainLength - 1))
    (hrun : ContainsRun f trace (recoverChain parameter lay tree leaf chainIdx digit value))
    (hforward : ¬ForwardMatch f parameter lay tree leaf chainIdx secret reference trace) :
    walkValue f parameter lay tree leaf chainIdx digit.val value (reference.val - digit.val) =
      honestChain f parameter lay tree leaf chainIdx secret reference.val := by
  simpa only [Nat.add_sub_of_le hbelow] using recover_canonical_above f parameter lay tree leaf
    chainIdx secret reference digit value trace (reference.val - digit.val)
    (by omega) (by omega) hendpoint hrun hforward

theorem recover_value (reference digit : Digit) (value : Digest) (trace : List HashInput)
    (habove : reference.val ≤ digit.val)
    (hendpoint : evalWithAnswerFn f (recoverChain parameter lay tree leaf chainIdx digit value)
      = honestChain f parameter lay tree leaf chainIdx secret (chainLength - 1))
    (hrun : ContainsRun f trace (recoverChain parameter lay tree leaf chainIdx digit value))
    (hforward : ¬ForwardMatch f parameter lay tree leaf chainIdx secret reference trace) :
    value = honestChain f parameter lay tree leaf chainIdx secret digit.val := by
  simpa only [walkValue, chainWalk, evalWithAnswerFn_pure, Nat.add_zero] using
    recover_canonical_above f parameter lay tree leaf chainIdx secret reference digit value trace
      0 (by omega) (by omega) hendpoint hrun hforward

/-- The last verifier query before a lower digit reaches the reference frontier. -/
theorem recover_contact (reference digit : Digit) (value frontier : Digest) (trace : List HashInput)
    (hbelow : digit.val < reference.val)
    (hfrontier : walkValue f parameter lay tree leaf chainIdx digit.val value
      (reference.val - digit.val) = frontier)
    (hrun : ContainsRun f trace (recoverChain parameter lay tree leaf chainIdx digit value)) :
    Contact f parameter lay tree leaf chainIdx reference frontier trace := by
  have hd : reference.val ≤ chainLength - 1 := Nat.le_pred_of_lt reference.isLt
  let offset := reference.val - digit.val - 1
  have ho : digit.val + offset < chainLength - 1 := by dsimp [offset]; omega
  refine ⟨⟨digit.val + offset, ho⟩, walkValue f parameter lay tree leaf chainIdx digit.val value offset,
    by dsimp [offset]; omega, ?_, ?_⟩
  · exact hrun _ (chainWalk_query_mem f parameter lay tree leaf chainIdx digit.val
      (chainLength - 1 - digit.val) value offset (by dsimp [offset]; omega) ho)
  · rw [← walkValue_succ f parameter lay tree leaf chainIdx digit.val value offset ho,
      show offset + 1 = reference.val - digit.val by dsimp [offset]; omega]
    exact hfrontier

/-- A two-step deficit produces both linked queries, not merely the terminal preimage. -/
theorem recover_twoEdge (reference digit : Digit) (value frontier : Digest) (trace : List HashInput)
    (hbelow : digit.val + 2 ≤ reference.val)
    (hfrontier : walkValue f parameter lay tree leaf chainIdx digit.val value
      (reference.val - digit.val) = frontier)
    (hrun : ContainsRun f trace (recoverChain parameter lay tree leaf chainIdx digit value)) :
    TwoEdge f parameter lay tree leaf chainIdx reference frontier trace := by
  have hd : reference.val ≤ chainLength - 1 := Nat.le_pred_of_lt reference.isLt
  let first := reference.val - digit.val - 2
  let second := reference.val - digit.val - 1
  have hf : digit.val + first < chainLength - 1 := by dsimp [first]; omega
  have hs : digit.val + second < chainLength - 1 := by dsimp [second]; omega
  refine ⟨⟨digit.val + first, hf⟩, ⟨digit.val + second, hs⟩,
    walkValue f parameter lay tree leaf chainIdx digit.val value first,
    walkValue f parameter lay tree leaf chainIdx digit.val value second,
    by dsimp [first, second]; omega, by dsimp [second]; omega, ?_, ?_, ?_, ?_⟩
  · exact hrun _ (chainWalk_query_mem f parameter lay tree leaf chainIdx digit.val
      (chainLength - 1 - digit.val) value first (by dsimp [first]; omega) hf)
  · exact hrun _ (chainWalk_query_mem f parameter lay tree leaf chainIdx digit.val
      (chainLength - 1 - digit.val) value second (by dsimp [second]; omega) hs)
  · rw [← walkValue_succ f parameter lay tree leaf chainIdx digit.val value first hf,
      show first + 1 = second by dsimp [first, second]; omega]
  · rw [← walkValue_succ f parameter lay tree leaf chainIdx digit.val value second hs,
      show second + 1 = reference.val - digit.val by dsimp [second]; omega]
    exact hfrontier

end Chain
end FORS.Security
end

/-! ## Fors -/
@[expose] public section

/-!
Deterministic extraction for the FORS opening. An opening whose FORS public key (`T_k` of the
recovered roots) is the canonical one either opens every tree at its canonical secret with the
canonical path, or one of the verifier's actual queries uses a different input producing a canonical
value: a leaf (`LeafMatch`), a node at levels `1 .. a` (`NodeMatch`, the root being level `a`), or the
`T_k` input itself (`RootsMatch`, non-canonical roots compressing to the canonical key). No
collision-freeness or security assumption is used.
-/

open OracleComp OracleSpec

namespace FORS.Security

variable [Params]
open Concrete

namespace Fors

/-- The node domain of a FORS tree, read off its level and node index (outside the hashed levels, the
`T_k` address, which no fold uses). -/
def forsDomain (index : Index) (κ : FTree) (height position : Nat) : HashDomain :=
  if hheight : 0 < height ∧ height ≤ forsHeight then
    .forsNode index κ ⟨height - 1, by omega⟩ ⟨position % 2 ^ forsHeight, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  else .forsRoots index

/-- A FORS path, extended by zero. -/
def extendPath (path : Fin forsHeight → Digest) (level : Nat) : Digest :=
  if hlevel : level < forsHeight then path ⟨level, hlevel⟩ else 0

theorem merkleFold_forsFold (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (path : Fin forsHeight → Digest) (levels : Nat) (hlevels : levels ≤ forsHeight) (value : Digest) :
    merkleFold parameter (forsDomain index κ) leaf.val (extendPath path) levels value =
      (forsFold parameter index κ leaf path levels value : OracleComp HashSpec Digest) := by
  induction levels with
  | zero => rfl
  | succ levels ih =>
      have hl : levels < forsHeight := by omega
      rw [merkleFold, forsFold, ih (by omega)]
      apply bind_congr
      intro current
      rw [dite_eq_left hl]
      have hdom : forsDomain index κ (levels + 1) (leaf.val / 2 ^ (levels + 1)) =
          .forsNode index κ ⟨levels, hl⟩ ⟨leaf.val / 2 ^ (levels + 1),
            Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt⟩ := by
        rw [forsDomain, dite_eq_left ⟨by omega, by omega⟩]
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) leaf.isLt))
      rw [hdom, extendPath, dite_eq_left hl]
      cases leaf.val.testBit levels <;> rfl

section Tree

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (κ : FTree)
  (seed : MasterSeed)

/-- The canonical path of a leaf. -/
def canonicalPath (leaf : FLeaf) (level : Fin forsHeight) : Digest :=
  Completeness.forsNodeValue f parameter index κ seed level.val (Nat.xor (leaf.val / 2 ^ level.val) 1)

/-- The leaf a secret hashes to. -/
def leafValue (leaf : FLeaf) (secret : Digest) : Digest :=
  evalWithAnswerFn f (forsLeafHash parameter index κ leaf secret : OracleComp HashSpec Digest)

/-- The root an opening reaches: its leaf folded through all `a` levels. -/
def recoveredRoot (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest) : Digest :=
  evalWithAnswerFn f (forsFold parameter index κ leaf path forsHeight
    (leafValue f parameter index κ leaf secret) : OracleComp HashSpec Digest)

theorem leafValue_canonical (leaf : FLeaf) :
    leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf) =
      Completeness.forsNodeValue f parameter index κ seed 0 leaf.val := by
  rw [Completeness.forsNodeValue_zero, leafValue, forsLeafHash, Completeness.eval_tweakableHash]
  rfl

theorem canonical_root (leaf : FLeaf) :
    recoveredRoot f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf)
      (canonicalPath f parameter index κ seed leaf) = Completeness.rootValue f parameter index seed κ := by
  rw [recoveredRoot, leafValue_canonical]
  have h := Completeness.eval_forsFold_path f parameter index κ seed leaf
    (canonicalPath f parameter index κ seed leaf) forsHeight le_rfl (fun _ _ _ => rfl)
  rw [Nat.div_eq_of_lt leaf.isLt] at h
  exact h

/-- A selected secret differs but its leaf query produces the canonical leaf. -/
def LeafMatch (leaf : FLeaf) (secret : Digest) : Prop :=
  secret ≠ Completeness.forsSecretValue f parameter index κ seed leaf ∧
  leafValue f parameter index κ leaf secret =
    leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf)

/-- A node query on this opening hits the canonical value at the same tree address. -/
def NodeMatch (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest) (level : Nat) : Prop :=
  MerkleMatch f parameter (forsDomain index κ) leaf.val leaf.val (extendPath path)
    (extendPath (canonicalPath f parameter index κ seed leaf))
    (leafValue f parameter index κ leaf secret)
    (leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf)) level

/-- One tree of an opening that reaches the canonical root: the opening is canonical, or its leaf
query or one of its `a` node queries hits a canonical value from another input. -/
theorem tree_classification (leaf : FLeaf) (secret : Digest) (path : Fin forsHeight → Digest)
    (hroot : recoveredRoot f parameter index κ leaf secret path = Completeness.rootValue f parameter index seed κ) :
    (secret = Completeness.forsSecretValue f parameter index κ seed leaf ∧
      path = canonicalPath f parameter index κ seed leaf) ∨
    LeafMatch f parameter index κ seed leaf secret ∨
    ∃ level, level < forsHeight ∧ NodeMatch f parameter index κ seed leaf secret path level := by
  have hfold : merkleValue f parameter (forsDomain index κ) leaf.val (extendPath path)
      (leafValue f parameter index κ leaf secret) forsHeight =
    merkleValue f parameter (forsDomain index κ) leaf.val
      (extendPath (canonicalPath f parameter index κ seed leaf))
      (leafValue f parameter index κ leaf (Completeness.forsSecretValue f parameter index κ seed leaf))
      forsHeight := by
    simp only [merkleValue, merkleFold_forsFold _ _ _ _ _ _ le_rfl]
    exact hroot.trans (canonical_root f parameter index κ seed leaf).symm
  rcases merkleFold_same_index f parameter _ leaf.val _ _ _ _ forsHeight hfold with
    ⟨hleaf, hpath⟩ | hmatch
  · by_cases hsecret : secret = Completeness.forsSecretValue f parameter index κ seed leaf
    · refine Or.inl ⟨hsecret, ?_⟩
      funext level
      simpa only [extendPath, dite_eq_left level.isLt] using hpath level.val level.isLt
    · exact Or.inr (Or.inl ⟨hsecret, hleaf⟩)
  · exact Or.inr (Or.inr hmatch)

end Tree

section Key

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index) (seed : MasterSeed)

/-- The `k` roots an opening reaches: what `T_k` compresses. -/
def roots (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : ForsKey :=
  fun κ => recoveredRoot f parameter index κ (leaves κ) (opening κ).secret (opening κ).path

/-- Every selected secret and path is canonical. -/
def Opening (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  ∀ κ, (opening κ).secret = Completeness.forsSecretValue f parameter index κ seed (leaves κ) ∧
    (opening κ).path = canonicalPath f parameter index κ seed (leaves κ)

/-- Non-canonical roots whose `T_k` query produces the canonical FORS public key. -/
def RootsMatch (roots : ForsKey) : Prop :=
  roots ≠ (fun κ => Completeness.rootValue f parameter index seed κ) ∧
  evalWithAnswerFn f (forsPublicKey parameter index roots : OracleComp HashSpec Digest) =
    evalWithAnswerFn f (forsPublicKey parameter index (fun κ => Completeness.rootValue f parameter index seed κ)
      : OracleComp HashSpec Digest)

/-- The exceptional branches: a leaf match, a node match at a hashed level, or a roots match. -/
def Exception (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) : Prop :=
  (∃ κ, LeafMatch f parameter index κ seed (leaves κ) (opening κ).secret) ∨
  (∃ κ level, level < forsHeight ∧
    NodeMatch f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path level) ∨
  RootsMatch f parameter index seed (roots f parameter index leaves opening)

theorem eval_forsRecover (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) =
      roots f parameter index leaves opening := by
  simp only [forsRecover, treeRecover, evalWithAnswerFn_bind, Completeness.eval_sequenceFin]
  rfl

/-- **Classification of a recovered FORS public key.** -/
theorem recover_classification (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hrecover : evalWithAnswerFn f (forsPublicKey parameter index
        (evalWithAnswerFn f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey))
        : OracleComp HashSpec Digest) =
      evalWithAnswerFn f (Seeded.forsKey parameter index seed : OracleComp HashSpec Digest)) :
    Opening f parameter index seed leaves opening ∨ Exception f parameter index seed leaves opening := by
  classical
  by_cases hroots : roots f parameter index leaves opening = fun κ => Completeness.rootValue f parameter index seed κ
  · by_cases hopening : Opening f parameter index seed leaves opening
    · exact Or.inl hopening
    · unfold Opening at hopening
      push Not at hopening
      obtain ⟨κ, hκ⟩ := hopening
      rcases tree_classification f parameter index κ seed (leaves κ) (opening κ).secret (opening κ).path
        (congrFun hroots κ) with hopen | hleaf | ⟨level, hlevel, hnode⟩
      · exact False.elim (hκ hopen.1 hopen.2)
      · exact Or.inr (Or.inl ⟨κ, hleaf⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨κ, level, hlevel, hnode⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨hroots, ?_⟩))
    rw [← eval_forsRecover, hrecover, Completeness.forsKey_eq]

/-- Every selected secret is explicitly hashed during recovery. -/
theorem leafInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree) :
    tweakableHashInput parameter (.forsLeaf index κ (leaves κ)) (valueBytes (opening κ).secret) ∈
      queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  rw [forsRecover]
  apply queriedInputs_sequenceFin_component f _ κ
  rw [treeRecover]
  apply queriedInputs_mono_bind_left
  simp only [forsLeafHash, queriedInputs_tweakableHash, List.mem_singleton]

theorem nodeInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) (κ : FTree) (level : Nat)
    (hlevel : level < forsHeight) :
    merkleInput f parameter (forsDomain index κ) (leaves κ).val (extendPath (opening κ).path)
      (leafValue f parameter index κ (leaves κ) (opening κ).secret) level ∈
        queriedInputs f (forsRecover parameter index leaves opening : OracleComp HashSpec ForsKey) := by
  rw [forsRecover]
  apply queriedInputs_sequenceFin_component f _ κ
  rw [treeRecover]
  apply queriedInputs_mono_bind_right
  rw [← merkleFold_forsFold _ _ _ _ _ _ le_rfl]
  exact merkleInput_mem f parameter _ _ _ _ _ _ hlevel

/-- The `T_k` input over the recovered roots is hashed after recovery. -/
theorem rootsInput_mem (leaves : FTree → FLeaf) (opening : FTree → TreeOpening) :
    tweakableHashInput parameter (.forsRoots index) (rootsPayload (roots f parameter index leaves opening)) ∈
      queriedInputs f (forsRecover parameter index leaves opening >>= forsPublicKey parameter index
        : OracleComp HashSpec Digest) := by
  apply queriedInputs_mono_bind_right
  rw [eval_forsRecover]
  simp only [forsPublicKey, queriedInputs_tweakableHash, List.mem_singleton]

/-- Every exceptional branch supplies an actual queried input of the recovery of the FORS public key
and a distinct canonical input with the same truncated output. -/
theorem Exception.queried_output_match (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (hexception : Exception f parameter index seed leaves opening) :
    ∃ input canonicalInput : HashInput,
      input ∈ queriedInputs f (forsRecover parameter index leaves opening >>= forsPublicKey parameter index
        : OracleComp HashSpec Digest) ∧
      input ≠ canonicalInput ∧ truncateHash (f input) = truncateHash (f canonicalInput) := by
  rcases hexception with ⟨κ, hne, heq⟩ | ⟨κ, level, hlevel, hnode⟩ | ⟨hne, heq⟩
  · refine ⟨tweakableHashInput parameter (.forsLeaf index κ (leaves κ)) (valueBytes (opening κ).secret),
      tweakableHashInput parameter (.forsLeaf index κ (leaves κ))
        (valueBytes (Completeness.forsSecretValue f parameter index κ seed (leaves κ))),
      queriedInputs_mono_bind_left f _ _ (leafInput_mem f parameter index leaves opening κ), ?_, ?_⟩
    · intro hinput
      exact hne (valueBytes_injective (List.append_cancel_left hinput))
    · simpa only [leafValue, forsLeafHash, Completeness.eval_tweakableHash] using heq
  · refine ⟨_, _, queriedInputs_mono_bind_left f _ _
      (nodeInput_mem f parameter index leaves opening κ level hlevel), hnode.2.1, ?_⟩
    exact hnode.2.2.trans (merkleValue_succ f parameter _ _ _ _ level)
  · refine ⟨tweakableHashInput parameter (.forsRoots index) (rootsPayload (roots f parameter index leaves opening)),
      tweakableHashInput parameter (.forsRoots index)
        (rootsPayload fun κ => Completeness.rootValue f parameter index seed κ),
      rootsInput_mem f parameter index leaves opening, ?_, ?_⟩
    · intro hinput
      exact hne (rootsPayload_injective (List.append_cancel_left hinput))
    · simpa only [Completeness.eval_forsPublicKey] using heq

end Key

end Fors
end FORS.Security
end

/-! ## Verifier -/
@[expose] public section

/-! The verifier's walk up the layers exposes, at every layer, its WOTS+C leaf and its Merkle fold in
its query trace: the bottom layer's key signs `T_k` of the recovered FORS roots, each layer above signs
the fold of the layer below, and the top layer's fold is the public root. -/

open OracleComp OracleSpec

namespace FORS.Security

variable [Params]

open Concrete

attribute [local semireducible] Concrete.verify
attribute [local irreducible] messageDigest forsRecover forsPublicKey otsLeaf treeFold

theorem layerUp_top : layerUp (numLayers - 1) = topLayer := by
  apply Fin.ext
  simp [layerUp, topLayer]

theorem verify_eq_layers (pk : PublicKey) (message : Message) (signature : Signature) :
    (Concrete.verify pk message signature : OracleComp HashSpec Bool) = (do
      let digest ← messageDigest pk.parameter pk.root message signature.randomness
      let index := digestIndex digest
      let roots ← forsRecover pk.parameter index (digestLeaves digest) signature.fors
      let forsKey ← forsPublicKey pk.parameter index roots
      let some root ← verifyLayers pk.parameter index signature numLayers (rootPayload forsKey)
        | return false
      return decide (root = pk.root)) := rfl

/-- Digest used by the verifier, from its single digest call. -/
def verificationDigest (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : MessageDigest :=
  evalWithAnswerFn f (messageDigest pk.parameter pk.root message signature.randomness :
    OracleComp HashSpec MessageDigest)

/-- The candidate FORS roots recovered before WOTS verification. -/
def verificationFors (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : ForsKey :=
  let digest := verificationDigest f pk message signature
  evalWithAnswerFn f (forsRecover pk.parameter (digestIndex digest) (digestLeaves digest)
    signature.fors : OracleComp HashSpec ForsKey)

/-! ### The walk up the layers -/

section Walk

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (index : Index)
  (signature : Signature)

/-- The one-time leaf the verifier recovers at a layer from its message, if the counter is admissible. -/
def layerLeaf (lay : Layer) (msg : HashInput) : Option Digest :=
  evalWithAnswerFn f (otsLeaf parameter lay (treeIndexAt index lay) (leafIndexAt index lay) msg
    (signature.layers lay).counter (signature.layers lay).chainValues : OracleComp HashSpec (Option Digest))

/-- The node the verifier folds a layer's leaf to with the layer's path. -/
def layerFold (lay : Layer) (value : Digest) : Digest :=
  evalWithAnswerFn f (treeFold parameter lay (treeIndexAt index lay) (leafIndexAt index lay)
    (signaturePath signature lay) (layerHeight lay) value : OracleComp HashSpec Digest)

/-- The message the verifier gives the key of the layer `k` steps above the bottom: `T_k` of the FORS
roots at the bottom, then the fold of the layer below. -/
def walkMessage (key : ForsKey) : Nat → HashInput
  | 0 => rootPayload (evalWithAnswerFn f (forsPublicKey parameter index key : OracleComp HashSpec Digest))
  | k + 1 => rootPayload (layerFold f parameter index signature (layerUp k)
      ((layerLeaf f parameter index signature (layerUp k) (walkMessage key k)).getD 0))

/-- The fold of the layer `k` steps above the bottom. -/
def walkFold (key : ForsKey) (k : Nat) : Digest :=
  layerFold f parameter index signature (layerUp k)
    ((layerLeaf f parameter index signature (layerUp k) (walkMessage f parameter index signature key k)).getD 0)

theorem walkMessage_succ (key : ForsKey) (k : Nat) :
    walkMessage f parameter index signature key (k + 1) =
      rootPayload (walkFold f parameter index signature key k) := rfl

/-- An accepted walk from the layer `k` steps above the bottom succeeds at every layer above, ends at
the top layer's fold, and runs the leaf recovery and the fold of every layer in its trace. -/
theorem walk_spec (key : ForsKey) (trace : List HashInput) :
    ∀ n k, k + n = numLayers → 0 < n → ∀ root,
      evalWithAnswerFn f (verifyLayers parameter index signature n
        (walkMessage f parameter index signature key k) : OracleComp HashSpec (Option Digest)) =
          some root →
      ContainsRun f trace (verifyLayers parameter index signature n
        (walkMessage f parameter index signature key k) : OracleComp HashSpec (Option Digest)) →
      root = walkFold f parameter index signature key (numLayers - 1) ∧
      ∀ j, k ≤ j → j < numLayers →
        (∃ value, layerLeaf f parameter index signature (layerUp j)
            (walkMessage f parameter index signature key j) = some value) ∧
        ContainsRun f trace (otsLeaf parameter (layerUp j) (treeIndexAt index (layerUp j))
          (leafIndexAt index (layerUp j)) (walkMessage f parameter index signature key j)
          (signature.layers (layerUp j)).counter (signature.layers (layerUp j)).chainValues) ∧
        ContainsRun f trace (treeFold parameter (layerUp j) (treeIndexAt index (layerUp j))
          (leafIndexAt index (layerUp j)) (signaturePath signature (layerUp j)) (layerHeight (layerUp j))
          ((layerLeaf f parameter index signature (layerUp j)
            (walkMessage f parameter index signature key j)).getD 0)) := by
  intro n
  induction n with
  | zero => intro k _ hn; exact absurd hn (Nat.lt_irrefl 0)
  | succ n ih =>
      intro k hkn _ root hroot hrun
      have hn : n < numLayers := by omega
      have hlay : (⟨n, hn⟩ : Layer) = layerUp k := by
        apply Fin.ext; simp only [layerUp]; omega
      rw [verifyLayers, dite_eq_left hn] at hroot hrun
      rw [hlay] at hroot hrun
      simp only [evalWithAnswerFn_bind] at hroot
      have hrunLeaf := hrun.bind_left
      have hrest := hrun.bind_right
      cases hleaf : layerLeaf f parameter index signature (layerUp k)
          (walkMessage f parameter index signature key k) with
      | none =>
          simp only [layerLeaf] at hleaf
          rw [hleaf] at hroot
          simp at hroot
      | some value =>
          have hleaf' := hleaf
          simp only [layerLeaf] at hleaf'
          rw [hleaf'] at hroot hrest
          simp only [evalWithAnswerFn_bind] at hroot
          have hrunFold := hrest.bind_left
          have hrest2 := hrest.bind_right
          have hfoldEq : walkFold f parameter index signature key k =
              evalWithAnswerFn f (treeFold parameter (layerUp k) (treeIndexAt index (layerUp k))
                (leafIndexAt index (layerUp k)) (signaturePath signature (layerUp k))
                (layerHeight (layerUp k)) value : OracleComp HashSpec Digest) := by
            simp only [walkFold, layerFold, hleaf, Option.getD_some]
          have hcur : ∀ j, k ≤ j → j < k + 1 → j < numLayers →
              (∃ value, layerLeaf f parameter index signature (layerUp j)
                  (walkMessage f parameter index signature key j) = some value) ∧
              ContainsRun f trace (otsLeaf parameter (layerUp j) (treeIndexAt index (layerUp j))
                (leafIndexAt index (layerUp j)) (walkMessage f parameter index signature key j)
                (signature.layers (layerUp j)).counter (signature.layers (layerUp j)).chainValues) ∧
              ContainsRun f trace (treeFold parameter (layerUp j) (treeIndexAt index (layerUp j))
                (leafIndexAt index (layerUp j)) (signaturePath signature (layerUp j))
                (layerHeight (layerUp j))
                ((layerLeaf f parameter index signature (layerUp j)
                  (walkMessage f parameter index signature key j)).getD 0)) := by
            intro j hj1 hj2 _
            have hj : j = k := by omega
            subst hj
            refine ⟨⟨value, hleaf⟩, hrunLeaf, ?_⟩
            rw [hleaf, Option.getD_some]
            exact hrunFold
          by_cases hzero : n = 0
          · subst hzero
            simp only [↓reduceIte, evalWithAnswerFn_pure, Option.some.injEq] at hroot
            have hk : k = numLayers - 1 := by omega
            subst hk
            refine ⟨hroot.symm.trans hfoldEq.symm, fun j hj1 hj2 => hcur j hj1 (by omega) hj2⟩
          · simp only [ite_eq_right hzero] at hroot hrest2
            have hmsg : rootPayload (evalWithAnswerFn f (treeFold parameter (layerUp k)
                (treeIndexAt index (layerUp k)) (leafIndexAt index (layerUp k))
                (signaturePath signature (layerUp k)) (layerHeight (layerUp k)) value
                  : OracleComp HashSpec Digest)) =
                walkMessage f parameter index signature key (k + 1) := by
              rw [walkMessage_succ, hfoldEq]
            rw [hmsg] at hroot hrest2
            obtain ⟨hr, hall⟩ := ih (k + 1) (by omega) (Nat.pos_of_ne_zero hzero) root hroot hrest2
            refine ⟨hr, fun j hj1 hj2 => ?_⟩
            by_cases hjk : j = k
            · exact hcur j hj1 (by omega) hj2
            · exact hall j (by omega) hj2

end Walk

/-- The index the verifier reads from its digest. -/
def verificationIndex (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : Index :=
  digestIndex (verificationDigest f pk message signature)

/-- The message the verifier gives the key of the layer `k` steps above the bottom. -/
def verificationMessage (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (k : Nat) : HashInput :=
  walkMessage f pk.parameter (verificationIndex f pk message signature) signature
    (verificationFors f pk message signature) k

/-- Successful verification recovers a leaf at every layer, folds the top layer's leaf to the
public root, and runs every layer's leaf recovery and fold in its trace. -/
theorem verified_layers (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature)
    (hverified : evalWithAnswerFn f (Concrete.verify pk message signature : OracleComp HashSpec Bool) = true) :
    walkFold f pk.parameter (verificationIndex f pk message signature) signature
        (verificationFors f pk message signature) (numLayers - 1) = pk.root ∧
    ∀ k, k < numLayers →
      (∃ value, layerLeaf f pk.parameter (verificationIndex f pk message signature) signature
          (layerUp k) (verificationMessage f pk message signature k) = some value) ∧
      ContainsRun f (queriedInputs f (Concrete.verify pk message signature : OracleComp HashSpec Bool))
        (otsLeaf pk.parameter (layerUp k)
          (treeIndexAt (verificationIndex f pk message signature) (layerUp k))
          (leafIndexAt (verificationIndex f pk message signature) (layerUp k))
          (verificationMessage f pk message signature k)
          (signature.layers (layerUp k)).counter (signature.layers (layerUp k)).chainValues) ∧
      ContainsRun f (queriedInputs f (Concrete.verify pk message signature : OracleComp HashSpec Bool))
        (treeFold pk.parameter (layerUp k)
          (treeIndexAt (verificationIndex f pk message signature) (layerUp k))
          (leafIndexAt (verificationIndex f pk message signature) (layerUp k))
          (signaturePath signature (layerUp k)) (layerHeight (layerUp k))
          ((layerLeaf f pk.parameter (verificationIndex f pk message signature) signature
            (layerUp k) (verificationMessage f pk message signature k)).getD 0)) := by
  have hrun : ContainsRun f
      (queriedInputs f (Concrete.verify pk message signature : OracleComp HashSpec Bool))
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) := fun _ hi => hi
  rw [verify_eq_layers] at hrun hverified
  simp only [evalWithAnswerFn_bind] at hverified
  have htail := hrun.bind_right.bind_right.bind_right
  have hstart : rootPayload (evalWithAnswerFn f (forsPublicKey pk.parameter
      (verificationIndex f pk message signature) (verificationFors f pk message signature)
        : OracleComp HashSpec Digest)) =
      walkMessage f pk.parameter (verificationIndex f pk message signature) signature
        (verificationFors f pk message signature) 0 := rfl
  change ContainsRun f _ (verifyLayers pk.parameter (verificationIndex f pk message signature) signature
    numLayers (rootPayload (evalWithAnswerFn f (forsPublicKey pk.parameter
      (verificationIndex f pk message signature) (verificationFors f pk message signature)
        : OracleComp HashSpec Digest))) >>= _) at htail
  rw [hstart] at htail
  have hwalkRun := htail.bind_left
  cases hwalk : evalWithAnswerFn f (verifyLayers pk.parameter (verificationIndex f pk message signature)
      signature numLayers (walkMessage f pk.parameter (verificationIndex f pk message signature) signature
        (verificationFors f pk message signature) 0) : OracleComp HashSpec (Option Digest)) with
  | none =>
      have hwalk' := hwalk
      simp only [walkMessage, verificationIndex, verificationFors] at hwalk'
      simp only [verificationDigest] at hwalk'
      simp only [hwalk', evalWithAnswerFn_pure, Bool.false_eq_true] at hverified
  | some root =>
      have hwalk' := hwalk
      simp only [walkMessage, verificationIndex, verificationFors] at hwalk'
      simp only [verificationDigest] at hwalk'
      simp only [hwalk', evalWithAnswerFn_pure, decide_eq_true_eq] at hverified
      obtain ⟨hr, hall⟩ := walk_spec f pk.parameter (verificationIndex f pk message signature) signature
        (verificationFors f pk message signature) _ numLayers 0 (Nat.zero_add _) numLayers_pos root hwalk
        (by simpa only [← verify_eq_layers pk message signature] using hwalkRun)
      exact ⟨hr.symm.trans hverified, fun k hk => hall k (Nat.zero_le k) hk⟩

end FORS.Security
end

/-! ## Wots -/
@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! WOTS+C extraction from the actual verifier trace.
The exceptional cases remain explicit: leaf or forward-chain output matches, two linked prefix
edges, two prefix contacts, or a unit-neighbor encoding together with one prefix contact. -/

open OracleComp OracleSpec

namespace FORS.Security.Wots

variable [Params]

open Concrete Chain

attribute [local irreducible] chainWalk

theorem leafPayload_injective {endpoints endpoints' : ChainIndex → Digest}
    (h : leafPayload endpoints = leafPayload endpoints') : endpoints = endpoints' :=
  flatMap_ofFn_injective valueBytes 18 valueBytes_length
    (fun _ _ => valueBytes_injective) h

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)

/-- The encoding's input: the message (an 18-byte root payload), then the counter, `BE_32(c)`. -/
def encodingInput (message : HashInput) (counter : Counter) : HashInput :=
  tweakableHashInput parameter (.encoding lay tree leaf) (message ++ bytesBE 4 counter)

theorem encodingInput_injective {message message' : HashInput} {counter counter' : Counter}
    (h : encodingInput parameter lay tree leaf message counter =
      encodingInput parameter lay tree leaf message' counter') :
    message = message' ∧ counter = counter' := by
  have hpayload := List.append_cancel_left h
  obtain ⟨hm, hc⟩ := List.append_inj' hpayload (by rw [bytesBE_length, bytesBE_length])
  exact ⟨hm, bytesBE_injective hc⟩

theorem encode_query_mem (message : HashInput) (counter : Counter) :
    encodingInput parameter lay tree leaf message counter ∈
      queriedInputs f (encode parameter lay tree leaf message counter) := by
  simp only [encode, queriedInputs_bind, queriedInputs_tweakableHash, queriedInputs_pure,
    List.append_nil, List.mem_singleton, encodingInput]

theorem decode_of_encode (message : HashInput) (counter : Counter) (candidate : Encoding)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some candidate) :
    TargetSum.decodeDigest (truncateHash (f (encodingInput parameter lay tree leaf message counter))) =
      some candidate := by
  simpa only [encode, evalWithAnswerFn_bind, Completeness.eval_tweakableHash,
    evalWithAnswerFn_pure, encodingInput] using hencode

theorem otsLeaf_chain_run (message : HashInput) (counter : Counter) (values : ChainIndex → Digest)
    (candidate : Encoding) (trace : List HashInput)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some candidate)
    (hrun : ContainsRun f trace (otsLeaf parameter lay tree leaf message counter values))
    (index : ChainIndex) :
    ContainsRun f trace (recoverChain parameter lay tree leaf index (candidate index) (values index)) := by
  have htail := hrun.bind_right
  rw [hencode] at htail
  exact ContainsRun.sequenceFin_component _ htail.bind_left index

theorem otsLeaf_leaf_query_mem (message : HashInput) (counter : Counter)
    (values : ChainIndex → Digest) (candidate : Encoding)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some candidate) :
    tweakableHashInput parameter (.leaf lay tree leaf)
      (leafPayload fun index => evalWithAnswerFn f
        (recoverChain parameter lay tree leaf index (candidate index) (values index))) ∈
      queriedInputs f (otsLeaf parameter lay tree leaf message counter values) := by
  rw [otsLeaf]
  apply queriedInputs_mono_bind_right
  rw [hencode]
  apply queriedInputs_mono_bind_right
  apply queriedInputs_mono_bind_left
  simp only [Completeness.eval_sequenceFin, leafHash, queriedInputs_tweakableHash,
    List.mem_singleton]

/-- A queried encoding output, at an 18-byte message as every verifier encodes, is a unit neighbor
of the reference at this lowered chain. -/
def EncodingMarker (reference : Encoding) (lowered : ChainIndex) (trace : List HashInput) : Prop :=
  ∃ message counter candidate, message.length = 18 ∧
    encodingInput parameter lay tree leaf message counter ∈ trace ∧
    TargetSum.decodeDigest
      (truncateHash (f (encodingInput parameter lay tree leaf message counter))) = some candidate ∧
    EncodingCode.UnitNeighborAt reference candidate lowered

theorem otsLeaf_marker (reference : Encoding) (message : HashInput) (hmessage : message.length = 18)
    (counter : Counter)
    (values : ChainIndex → Digest) (candidate : Encoding) (trace : List HashInput)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some candidate)
    (hrun : ContainsRun f trace (otsLeaf parameter lay tree leaf message counter values))
    (index : ChainIndex) (hneighbor : EncodingCode.UnitNeighborAt reference candidate index) :
    EncodingMarker f parameter lay tree leaf reference index trace :=
  ⟨message, counter, candidate, hmessage,
    hrun.bind_left _ (encode_query_mem f parameter lay tree leaf message counter),
    decode_of_encode f parameter lay tree leaf message counter candidate hencode, hneighbor⟩

variable (reference : Encoding) (secret : ChainIndex → Digest)

def frontier (index : ChainIndex) : Digest :=
  honestChain f parameter lay tree leaf index (secret index) (reference index).val

def ChainException (trace : List HashInput) : Prop :=
  (∃ index, ForwardMatch f parameter lay tree leaf index (secret index) (reference index) trace) ∨
  (∃ index, TwoEdge f parameter lay tree leaf index (reference index)
    (frontier f parameter lay tree leaf reference secret index) trace) ∨
  (∃ left right, left ≠ right ∧
    Contact f parameter lay tree leaf left (reference left)
      (frontier f parameter lay tree leaf reference secret left) trace ∧
    Contact f parameter lay tree leaf right (reference right)
      (frontier f parameter lay tree leaf reference secret right) trace) ∨
  (∃ index, EncodingMarker f parameter lay tree leaf reference index trace ∧
    Contact f parameter lay tree leaf index (reference index)
      (frontier f parameter lay tree leaf reference secret index) trace)

theorem otsLeaf_chain_classification (message : HashInput) (hmessage : message.length = 18) (counter : Counter)
    (values : ChainIndex → Digest) (candidate : Encoding) (trace : List HashInput)
    (hvalid : TargetSum.Valid reference)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some candidate)
    (hrun : ContainsRun f trace (otsLeaf parameter lay tree leaf message counter values))
    (hendpoints : ∀ index, evalWithAnswerFn f
      (recoverChain parameter lay tree leaf index (candidate index) (values index)) =
        honestChain f parameter lay tree leaf index (secret index) (chainLength - 1)) :
    (candidate = reference ∧ ∀ index,
      values index = frontier f parameter lay tree leaf reference secret index) ∨
      ChainException f parameter lay tree leaf reference secret trace := by
  by_cases hforward : ∃ index,
      ForwardMatch f parameter lay tree leaf index (secret index) (reference index) trace
  · exact Or.inr (Or.inl hforward)
  have hn (index : ChainIndex) :
      ¬ForwardMatch f parameter lay tree leaf index (secret index) (reference index) trace :=
    fun h => hforward ⟨index, h⟩
  have hc (index : ChainIndex) :=
    otsLeaf_chain_run f parameter lay tree leaf message counter values candidate trace hencode hrun index
  have hf (index : ChainIndex) (hb : (candidate index).val ≤ (reference index).val) :
      walkValue f parameter lay tree leaf index (candidate index).val (values index)
        ((reference index).val - (candidate index).val) =
          frontier f parameter lay tree leaf reference secret index :=
    recover_frontier f parameter lay tree leaf index (secret index) (reference index)
      (candidate index) (values index) trace hb (hendpoints index) (hc index) (hn index)
  have hcontact (index : ChainIndex) (hb : (candidate index).val < (reference index).val) :
      Contact f parameter lay tree leaf index (reference index)
        (frontier f parameter lay tree leaf reference secret index) trace :=
    recover_contact f parameter lay tree leaf index (reference index) (candidate index)
      (values index) _ trace hb (hf index (Nat.le_of_lt hb)) (hc index)
  have hcandidate := EncodingCode.decode_valid
    (decode_of_encode f parameter lay tree leaf message counter candidate hencode)
  rcases EncodingCode.valid_encoding_classification hvalid hcandidate with
    heq | ⟨index, hneighbor⟩ | ⟨index, hlarge⟩ | ⟨left, right, hne, hl, hr⟩
  · refine Or.inl ⟨heq.symm, ?_⟩
    intro index
    have hd := congrArg (fun word : Encoding => word index) heq
    simpa only [frontier, hd] using recover_value f parameter lay tree leaf index (secret index)
      (reference index) (candidate index) (values index) trace (by rw [hd])
      (hendpoints index) (hc index) (hn index)
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨index,
      otsLeaf_marker f parameter lay tree leaf reference message hmessage counter values candidate trace
        hencode hrun index hneighbor, ?_⟩)))
    have hd := hneighbor.2.2.1
    exact hcontact index (by omega)
  · exact Or.inr (Or.inr (Or.inl ⟨index,
      recover_twoEdge f parameter lay tree leaf index (reference index) (candidate index)
        (values index) _ trace hlarge (hf index (by omega)) (hc index)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨left, right, hne, hcontact left hl, hcontact right hr⟩)))

def canonicalLeaf : Digest := evalWithAnswerFn f (leafHash parameter lay tree leaf
  (fun index => honestChain f parameter lay tree leaf index (secret index) (chainLength - 1)))

/-- A distinct serialized endpoint vector reaches the canonical WOTS leaf. -/
def LeafOutputMatch (trace : List HashInput) : Prop :=
  ∃ endpoints : ChainIndex → Digest,
    leafPayload endpoints ≠ leafPayload
      (fun index => honestChain f parameter lay tree leaf index (secret index) (chainLength - 1)) ∧
    tweakableHashInput parameter (.leaf lay tree leaf) (leafPayload endpoints) ∈ trace ∧
    truncateHash (f (tweakableHashInput parameter (.leaf lay tree leaf) (leafPayload endpoints))) =
      canonicalLeaf f parameter lay tree leaf secret

/-- The complete WOTS verifier either recovers the reference word and frontier, or exposes
one of the explicit leaf, chain, prefix-contact, or encoding-neighbor witnesses. -/
theorem otsLeaf_classification (message : HashInput) (hmessage : message.length = 18) (counter : Counter)
    (values : ChainIndex → Digest) (candidate : Encoding) (trace : List HashInput)
    (hvalid : TargetSum.Valid reference)
    (hencode : evalWithAnswerFn f (encode parameter lay tree leaf message counter
      : OracleComp HashSpec (Option Encoding)) = some candidate)
    (hrun : ContainsRun f trace (otsLeaf parameter lay tree leaf message counter values))
    (hleaf : evalWithAnswerFn f (otsLeaf parameter lay tree leaf message counter values
      : OracleComp HashSpec (Option Digest)) = some (canonicalLeaf f parameter lay tree leaf secret)) :
    (candidate = reference ∧ ∀ index,
      values index = frontier f parameter lay tree leaf reference secret index) ∨
      LeafOutputMatch f parameter lay tree leaf secret trace ∨
      ChainException f parameter lay tree leaf reference secret trace := by
  let endpoints := fun index => evalWithAnswerFn f
    (recoverChain parameter lay tree leaf index (candidate index) (values index))
  have heval : evalWithAnswerFn f (leafHash parameter lay tree leaf endpoints) =
      canonicalLeaf f parameter lay tree leaf secret := by
    simpa only [otsLeaf, evalWithAnswerFn_bind, hencode, Completeness.eval_sequenceFin,
      evalWithAnswerFn_pure, Option.some.injEq, endpoints] using hleaf
  by_cases hp : leafPayload endpoints = leafPayload
      (fun index => honestChain f parameter lay tree leaf index (secret index) (chainLength - 1))
  · have hs := otsLeaf_chain_classification f parameter lay tree leaf reference secret message hmessage counter
      values candidate trace hvalid hencode hrun (fun index => congrFun (leafPayload_injective hp) index)
    exact hs.imp_right Or.inr
  · refine Or.inr (Or.inl ⟨endpoints, hp, ?_, ?_⟩)
    · exact hrun _ (otsLeaf_leaf_query_mem f parameter lay tree leaf message counter values candidate hencode)
    · simpa only [leafHash, Completeness.eval_tweakableHash] using heval

end FORS.Security.Wots
end

/-! ## Hidden -/
@[expose] public section

/-! The stopped hidden-row proof uses one hidden predecessor guess or one noncanonical
output match at a chain address, and one query of an unrevealed FORS secret. The older two-edge/contact extraction implies this simpler
event without a small-query assumption or an honest-signature premise. -/

open OracleComp OracleSpec

namespace FORS.Security.Wots

variable [Params]
open Concrete Chain

variable (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (lay : Layer)
  (tree : TreeIndex) (leaf : LeafIndex) (reference : Encoding) (secret : ChainIndex → Digest)

def HiddenPredecessor (trace : List HashInput) : Prop :=
  ∃ (index : ChainIndex) (step : ChainStep), step.val < (reference index).val ∧
    tweakableHashInput parameter (.chain lay tree leaf index step)
      (valueBytes (honestChain f parameter lay tree leaf index (secret index) step.val)) ∈ trace

def ChainOutputMatch (trace : List HashInput) : Prop :=
  ∃ (index : ChainIndex) (step : ChainStep) (payload : Digest),
    tweakableHashInput parameter (.chain lay tree leaf index step) (valueBytes payload) ∈ trace ∧
    ChainHit f parameter lay tree leaf index (secret index) step.val step.isLt payload

theorem contact_hidden_or_output (trace : List HashInput) (index : ChainIndex)
    (h : Contact f parameter lay tree leaf index (reference index)
      (frontier f parameter lay tree leaf reference secret index) trace) :
    HiddenPredecessor f parameter lay tree leaf reference secret trace ∨
      ChainOutputMatch f parameter lay tree leaf secret trace := by
  obtain ⟨step, payload, hstep, htrace, hvalue⟩ := h
  by_cases heq : payload = honestChain f parameter lay tree leaf index (secret index) step.val
  · exact Or.inl ⟨index, step, by omega, heq ▸ htrace⟩
  · refine Or.inr ⟨index, step, payload, htrace, heq, ?_⟩
    simpa only [frontier, hstep] using hvalue

/-- Each old chain exceptional case exposes an actual hidden-input guess or a distinct-input
hit on the canonical next value. No probability estimate is used in this conversion. -/
theorem ChainException.hidden_or_output {trace : List HashInput}
    (h : ChainException f parameter lay tree leaf reference secret trace) :
    HiddenPredecessor f parameter lay tree leaf reference secret trace ∨
      ChainOutputMatch f parameter lay tree leaf secret trace := by
  rcases h with ⟨index, step, payload, _, htrace, hhit⟩ |
    ⟨index, first, second, payload, middle, _, hsecond, _, htrace, _, hvalue⟩ |
    ⟨left, right, _, hcontact, _⟩ | ⟨index, _, hcontact⟩
  · exact Or.inr ⟨index, step, payload, htrace, hhit⟩
  · exact contact_hidden_or_output f parameter lay tree leaf reference secret trace index
      ⟨second, middle, hsecond, htrace, hvalue⟩
  · exact contact_hidden_or_output f parameter lay tree leaf reference secret trace left hcontact
  · exact contact_hidden_or_output f parameter lay tree leaf reference secret trace index hcontact

end FORS.Security.Wots

namespace FORS.Security.Fors

variable [Params]
open Concrete

/-- An unrevealed honest FORS secret was queried at its leaf. -/
def HiddenSecretQuery (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (revealed : Disclosures) (trace : List HashInput) : Prop :=
  ∃ (index : Index) (κ : FTree) (leaf : FLeaf), leaf ∉ revealed index κ ∧
    tweakableHashInput parameter (.forsLeaf index κ leaf)
      (valueBytes (Completeness.forsSecretValue f parameter index κ seed leaf)) ∈ trace

/-- A canonical opening outside the disclosure coverage hashes an unrevealed honest secret during
the actual verification. The disclosure table can depend on the whole past. -/
theorem Opening.covered_or_hidden (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (index : Index) (seed : MasterSeed) (leaves : FTree → FLeaf) (opening : FTree → TreeOpening)
    (revealed : Disclosures) (trace : List HashInput)
    (hopening : Opening f parameter index seed leaves opening)
    (hrun : ContainsRun f trace (forsRecover parameter index leaves opening)) :
    Covered revealed (index, leaves) ∨ HiddenSecretQuery f parameter seed revealed trace := by
  classical
  by_cases hcovered : Covered revealed (index, leaves)
  · exact Or.inl hcovered
  · right
    simp only [Covered, not_forall] at hcovered
    obtain ⟨κ, hnot⟩ := hcovered
    refine ⟨index, κ, leaves κ, hnot, hrun _ ?_⟩
    have hmem := leafInput_mem f parameter index leaves opening κ
    rwa [(hopening κ).1] at hmem

end FORS.Security.Fors
end

/-! ## Signature -/
@[expose] public section

/-!
The interface of deterministic extraction from an accepted candidate signature: its index and
verifier trace, the canonical FORS roots and the canonical message of every layer's WOTS+C key on
the index's path (the root of the honest tree below it, the FORS key at the bottom), reference
certificates for the counter and word of each key, canonical openings, and the explicit exceptional
branches (`ForsException`, `Exception`). `Classification/Accepted` proves the
classification of accepted signatures.
-/

open OracleComp OracleSpec

namespace FORS.Security.SignatureWitness

variable [Params]

open Concrete

attribute [local irreducible] messageDigest forsRecover otsLeaf treeFold
  Seeded.forsKey Seeded.treeRoot Seeded.treePath chainWalk encode

def index (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : Index := digestIndex (verificationDigest f pk message signature)

def trace (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) : List HashInput :=
  queriedInputs f (Concrete.verify pk message signature : OracleComp HashSpec Bool)

/-- The canonical FORS roots of the instance at `leaf`, which `T_k` compresses to its FORS key. -/
def canonicalFors (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) : ForsKey :=
  fun κ => Completeness.rootValue f parameter leaf seed κ

/-- The canonical message of a WOTS+C key: the root of the honest tree below it, or the FORS key
of its instance at the bottom layer. -/
def keyMessageValue (f : QueryImpl HashSpec Id) (parameter : PublicParameter) (seed : MasterSeed)
    (key : OtsKey) : HashInput :=
  evalWithAnswerFn f (Seeded.keyMessage parameter seed key.1 key.2.1 key.2.2 : OracleComp HashSpec HashInput)

/-- The canonical message of the WOTS+C key of layer `lay` on the path of `leaf`. -/
def canonicalMessage (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) : HashInput :=
  keyMessageValue f parameter seed (keyAt leaf lay)

theorem canonicalMessage_eq (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (leaf : Index)
    (lay : Layer) :
    canonicalMessage f sk.parameter sk.seed leaf lay = Completeness.layerMessageValue f sk leaf lay := rfl

/-- The bottom key signs the FORS key, `T_k` of the canonical roots. -/
theorem canonicalMessage_bottom (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) :
    canonicalMessage f parameter seed leaf (layerUp 0) = rootPayload (evalWithAnswerFn f
      (forsPublicKey parameter leaf (canonicalFors f parameter seed leaf) : OracleComp HashSpec Digest)) := by
  have h := Completeness.layerMessageValue_bottom f ⟨seed, 0, parameter, 0⟩ leaf
  rw [Completeness.forsKey_eq] at h
  exact h

/-- A key above the bottom signs the root of the tree below on the path. -/
theorem canonicalMessage_succ (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (j : Nat) (hj : j + 1 < numLayers) :
    canonicalMessage f parameter seed leaf (layerUp (j + 1)) =
      rootPayload (evalWithAnswerFn f (Seeded.treeRoot parameter (layerUp j)
        (treeIndexAt leaf (layerUp j)) seed : OracleComp HashSpec Digest)) := by
  have hbelow : (layerUp (j + 1)).val + 1 < numLayers := by simp only [layerUp]; omega
  have hlay : (⟨(layerUp (j + 1)).val + 1, hbelow⟩ : Layer) = layerUp j := by
    apply Fin.ext; simp only [layerUp]; omega
  have h := Completeness.layerMessageValue_above f ⟨seed, 0, parameter, 0⟩ leaf (layerUp (j + 1)) hbelow
  rw [hlay] at h
  exact h

/-- The key of layer `lay` on the path of `leaf`, at the canonical message. -/
abbrev keyTree (leaf : Index) (lay : Layer) : TreeIndex := treeIndexAt leaf lay
abbrev keyLeaf (leaf : Index) (lay : Layer) : LeafIndex := leafIndexAt leaf lay

/-- A concrete reference counter certifies the valid WOTS encoding of the canonical message of the
key of layer `lay` on the path of `leaf`. -/
def ReferenceCertificate (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (leaf : Index) (lay : Layer) (counter : Counter) (word : Encoding) : Prop :=
  evalWithAnswerFn f (encode parameter lay (keyTree leaf lay) (keyLeaf leaf lay)
    (canonicalMessage f parameter seed leaf lay) counter : OracleComp HashSpec (Option Encoding)) = some word

/-- The FORS recovery and its `T_k` are always part of the complete verifier's actual execution. -/
theorem verification_fors_run (f : QueryImpl HashSpec Id) (pk : PublicKey)
    (message : Message) (signature : Signature) :
    ContainsRun f (trace f pk message signature)
      (forsRecover pk.parameter (index f pk message signature)
        (digestLeaves (verificationDigest f pk message signature)) signature.fors >>=
          forsPublicKey pk.parameter (index f pk message signature)) := by
  have hrun : ContainsRun f
      (queriedInputs f (Concrete.verify pk message signature : OracleComp HashSpec Bool))
      (Concrete.verify pk message signature : OracleComp HashSpec Bool) := fun _ hi => hi
  rw [verify_eq_layers] at hrun
  have h := hrun.bind_right
  rw [← bind_assoc] at h
  simpa only [← verify_eq_layers, trace, index, verificationDigest] using h.bind_left

theorem canonical_wots_leaf (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    Completeness.node f parameter lay tree seed 0 leaf.val =
      Wots.canonicalLeaf f parameter lay tree leaf
        (Completeness.otsSecret f parameter lay tree leaf seed) := by
  rw [Completeness.node_zero]
  rfl

/-- A successful honest WOTS layer supplies its reference certificate and exact published values.
The counter is the counter actually returned by the signer, rather than an arbitrary valid one. -/
theorem reference_of_signLayer (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (leaf : Index)
    (lay : Layer) (part : LayerSignature lay)
    (hsign : evalWithAnswerFn f (Seeded.signLayer sk leaf lay :
      OracleComp HashSpec (Option (LayerSignature lay))) = some part) :
    ∃ word, ReferenceCertificate f sk.parameter sk.seed leaf lay part.counter word ∧
      part.chainValues = Wots.frontier f sk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) word
        (Completeness.otsSecret f sk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) sk.seed) ∧
      part.path = evalWithAnswerFn f (Seeded.treePath sk.parameter lay (keyTree leaf lay) sk.seed
        (keyLeaf leaf lay) : OracleComp HashSpec (Fin (layerHeight lay) → Digest)) := by
  obtain ⟨hots, hpath⟩ := Completeness.signLayer_spec f sk leaf lay hsign
  obtain ⟨word, hencode, hvalues⟩ := Completeness.otsSignFrom_spec f sk.parameter lay
    (treeIndexAt leaf lay) (leafIndexAt leaf lay) sk.seed
    (Completeness.layerMessageValue f sk leaf lay) encodingAttemptLimit 0 hots
  refine ⟨word, ?_, funext hvalues, hpath⟩
  unfold ReferenceCertificate
  rw [canonicalMessage_eq]
  exact hencode

/-- Exact canonical components of one layer of a signature: its counter, the chain values of the
reference word and the honest path of its key on the index's path. -/
def CanonicalLayer (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed) (leaf : Index)
    (signature : Signature) (lay : Layer) (referenceCounter : Counter) (referenceWord : Encoding) : Prop :=
  (signature.layers lay).counter = referenceCounter ∧
    (signature.layers lay).chainValues = Wots.frontier f pk.parameter lay (keyTree leaf lay)
      (keyLeaf leaf lay) referenceWord
      (Completeness.otsSecret f pk.parameter lay (keyTree leaf lay) (keyLeaf leaf lay) seed) ∧
    (signature.layers lay).path = evalWithAnswerFn f
      (Seeded.treePath pk.parameter lay (keyTree leaf lay) seed (keyLeaf leaf lay) :
        OracleComp HashSpec (Fin (layerHeight lay) → Digest))

/-- Exact retained-leaf components of a canonical signature. The message and randomizer are
unrestricted; they select the index and the FORS leaves through the actual message digest. -/
def CanonicalOpening (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) (referenceCounter : Layer → Counter)
    (referenceWord : Layer → Encoding) : Prop :=
  let leaf := index f pk message signature
  Landed pk.parameter leaf ∧
    (∀ lay, CanonicalLayer f pk seed leaf signature lay (referenceCounter lay) (referenceWord lay)) ∧
    Fors.Opening f pk.parameter leaf seed (digestLeaves (verificationDigest f pk message signature))
      signature.fors

/-- All canonical signature components are fixed by the message, randomizer, reference counters
and reference words. This is equality of the complete signature structure. -/
theorem canonicalOpening_unique (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (left right : Signature) (counter : Layer → Counter) (word : Layer → Encoding)
    (hleft : CanonicalOpening f pk seed message left counter word)
    (hright : CanonicalOpening f pk seed message right counter word)
    (hrandomness : left.randomness = right.randomness) : left = right := by
  have hdigest : verificationDigest f pk message left = verificationDigest f pk message right := by
    simp only [verificationDigest, hrandomness]
  have hindex : index f pk message left = index f pk message right := congrArg digestIndex hdigest
  obtain ⟨_, hlayersL, hforsL⟩ := hleft
  obtain ⟨_, hlayersR, hforsR⟩ := hright
  have hlayers : left.layers = right.layers := by
    funext lay
    obtain ⟨hcounterL, hvaluesL, hpathL⟩ := hlayersL lay
    obtain ⟨hcounterR, hvaluesR, hpathR⟩ := hlayersR lay
    have hcounter : (left.layers lay).counter = (right.layers lay).counter :=
      hcounterL.trans hcounterR.symm
    have hvalues : (left.layers lay).chainValues = (right.layers lay).chainValues := by
      rw [hvaluesL, hvaluesR, hindex]
    have hpath : (left.layers lay).path = (right.layers lay).path := by
      rw [hpathL, hpathR, hindex]
    rcases hl : left.layers lay with ⟨cl, vl, pl⟩
    rcases hr : right.layers lay with ⟨cr, vr, pr⟩
    rw [hl, hr] at hcounter hvalues hpath
    simp only at hcounter hvalues hpath
    subst hcounter hvalues hpath
    rfl
  have hfors : left.fors = right.fors := by
    funext κ
    obtain ⟨hsL, hpL⟩ := hforsL κ
    obtain ⟨hsR, hpR⟩ := hforsR κ
    rw [hindex, hdigest] at hsL hpL
    rcases hl : left.fors κ with ⟨sl, pl⟩
    rcases hr : right.fors κ with ⟨sr, pr⟩
    rw [hl] at hsL hpL
    rw [hr] at hsR hpR
    simp only at hsL hpL hsR hpR
    rw [hsL, hsR, hpL, hpR]
  cases left
  cases right
  cases hrandomness
  cases hfors
  cases hlayers
  rfl

attribute [local irreducible] Seeded.signLayer Seeded.forsOpen sequenceFin

/-- Honest assembly preserves its selected randomizer exactly. -/
theorem finishSign_randomness (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (message : Message) (randomness : Randomness) (signature : Signature)
    (hsign : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some signature) :
    signature.randomness = randomness := by
  rw [Seeded.finishSign] at hsign
  simp only [evalWithAnswerFn_bind] at hsign
  split at hsign
  next =>
    simp only [evalWithAnswerFn_pure, Option.some.injEq] at hsign
    subst signature
    rfl
  next => simp at hsign

/-- A successful honest assembly supplies a canonical opening and its concrete reference
certificates. Only the randomizer's actual landing condition is required. -/
theorem canonical_of_finishSign (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey)
    (message : Message) (randomness : Randomness) (signature : Signature)
    (hland : Landed sk.parameter (digestIndex (Completeness.digestValue f sk message randomness)))
    (hsign : evalWithAnswerFn f (Seeded.finishSign sk message randomness) = some signature) :
    ∃ word : Layer → Encoding,
      (∀ lay, ReferenceCertificate f sk.parameter sk.seed
        (index f ⟨sk.root, sk.parameter⟩ message signature) lay (signature.layers lay).counter (word lay)) ∧
      CanonicalOpening f ⟨sk.root, sk.parameter⟩ sk.seed message signature
        (fun lay => (signature.layers lay).counter) word := by
  obtain ⟨hland, hfors, hlayers⟩ := Completeness.finishSign_spec f sk message randomness hland hsign
  choose word href hvalues hpath using fun lay => reference_of_signLayer f sk _ lay _ (hlayers lay)
  refine ⟨word, href, hland, fun lay => ⟨rfl, hvalues lay, hpath lay⟩, ?_⟩
  intro κ
  have hκ := congrFun hfors κ
  simp only [Seeded.forsOpen, Completeness.eval_sequenceFin, Completeness.eval_treeOpen] at hκ
  refine ⟨?_, ?_⟩
  · rw [hκ]; rfl
  · rw [hκ]; rfl

/-- The detailed FORS exception also supplies a distinct-input match in the complete verifier. -/
def ForsException (f : QueryImpl HashSpec Id) (pk : PublicKey) (seed : MasterSeed)
    (message : Message) (signature : Signature) : Prop :=
  Fors.Exception f pk.parameter (index f pk message signature) seed
    (digestLeaves (verificationDigest f pk message signature)) signature.fors ∧
  ∃ input canonicalInput, input ∈ trace f pk message signature ∧ input ≠ canonicalInput ∧
    truncateHash (f input) = truncateHash (f canonicalInput)

end FORS.Security.SignatureWitness
end

/-! ## Configurations -/
@[expose] public section

/-! **The configuration's size and verification cost.** Height 26, three layers of 10 + 8 + 8, FORS
of 28 trees of height 10, Keccak-256 (`Layout.signature_size`, `Ram.Lang.verification_compressions`): the
theorems below hold for every `Params` of the configuration, whatever its signature limit. -/

open OracleComp

namespace FORS.Configurations

variable [Params]

open Concrete Cost

section h26_layered_k28

variable (hH : totalHeight = 26) (hd : numLayers = 3) (hk : forsTrees = 28) (ha : forsHeight = 10)
include hH hd hk ha

/-- Signature size, height 26, layers 10 + 8 + 8, `k = 28`: 9,930 bytes. -/
theorem size_h26_layered_k28 (signature : Signature) : (serializeSignature signature).length = 9930 := by
  rw [signature_size, hH, hd, hk, ha]

/-- Keccak-256, height 26, layers 10 + 8 + 8, `k = 28`: an accepted signature costs 596 Keccak-f permutations. -/
theorem keccak256_h26_layered_k28 (f : QueryImpl HashSpec Id) (pk : PublicKey) (message : Message)
    (signature : Signature) (haccept : evalWithAnswerFn f (Concrete.verify pk message signature
      : OracleComp HashSpec Bool) = true) :
    verifyCompressions .keccak256 f pk message signature = 596 := by
  have hcalls : digestCalls = 2 := by
    have hℓ := Params.lowerHeight_ge
    have hle := Params.lower_le
    have hbottom : bottomHeight = lowerHeight := by
      unfold bottomHeight layerHeight
      rw [ite_eq_right (by simp only [hd]; omega)]
    unfold digestCalls digestBytes mdBytes treeIndexBytes leafIndexBytes
    rw [hbottom, hH, hk, ha]
    rw [hH, hd] at hle
    omega
  have hdigest : digestCost .keccak256 = 2 := by
    unfold digestCost
    rw [Finset.sum_congr rfl fun call _ => show HashFn.cost .keccak256 (132 + call.val) = 1 by
      have := Security.digestCall_lt call
      simp only [HashFn.cost]
      omega]
    simp [hcalls]
  rw [verification_compressions _ f pk message signature haccept, verifyCost, treeCost, hdigest, hH, hd,
    hk, ha]
  rfl

end h26_layered_k28

end FORS.Configurations
end

/-! ## Price -/
@[expose] public section

/-! The FORS price over multisets of disclosed kept views. A target view is covered when, in every
tree, the leaf it selects is disclosed by a disclosed view at the same index. The cover indicator is
monotone (it is not supermodular: a second cover adds nothing). The fresh-digest price averages it
over a uniform landed digest. -/

open ENNReal

namespace FORS.Security.ForsPrice

variable [Params]

open Concrete FORS.Base.Domination


abbrev View := Lifetime.KeptDigestView

/-- Some disclosed view at the target's index discloses the leaf the target selects in tree `κ`. -/
def TreeCovered (target : View) (κ : FTree) (disclosed : Multiset View) : Prop :=
  ∃ v ∈ disclosed, v.1 = target.1 ∧ v.2 κ = target.2 κ

/-- Every tree the target selects is covered. -/
def CoverAll (target : View) (disclosed : Multiset View) : Prop :=
  ∀ κ, TreeCovered target κ disclosed

theorem treeCovered_mono {target : View} {κ : FTree} {small large : Multiset View}
    (hle : small ≤ large) (h : TreeCovered target κ small) : TreeCovered target κ large := by
  obtain ⟨v, hv, h1, h2⟩ := h
  exact ⟨v, Multiset.mem_of_le hle hv, h1, h2⟩

open Classical in
/-- **The witness**: the cover indicator of a target. -/
noncomputable def witness (target : View) (disclosed : Multiset View) : ℝ≥0∞ :=
  if CoverAll target disclosed then 1 else 0

theorem witness_le_one (target : View) (disclosed : Multiset View) : witness target disclosed ≤ 1 := by
  unfold witness; split_ifs <;> simp

theorem witness_ne_top (target : View) (disclosed : Multiset View) : witness target disclosed ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (witness_le_one target disclosed)

theorem witness_mono (target : View) : Monotone' (witness target) := by
  intro small large hle
  unfold witness
  by_cases hs : CoverAll target small
  · have hl : CoverAll target large := fun κ => treeCovered_mono hle (hs κ)
    rw [ite_eq_left hs, ite_eq_left hl]
  · rw [ite_eq_right hs]; exact zero_le

/-! ### The fresh-digest price and its excess over a baseline -/

theorem mono_const_mul {V : Type} {g : Multiset V → ℝ≥0∞} (hg : Monotone' g) (c : ℝ≥0∞) :
    Monotone' fun d => c * g d := fun _ _ hle => mul_le_mul_right (hg _ _ hle) c

theorem mono_freshAvg' {V W : Type} (U : Finset W) {h : W → Multiset V → ℝ≥0∞} (hh : ∀ u, Monotone' (h u)) :
    Monotone' fun d => freshAvg U fun u => h u d :=
  fun _ _ hle => freshAvg_mono U fun u _ => hh u _ _ hle

/-- Probability that a uniform digest lands in the kept subtree. -/
noncomputable def landing : ℝ≥0∞ := ((2 ^ (totalHeight - subtreeHeight) : ℕ) : ℝ≥0∞)⁻¹

theorem landing_le_one : landing ≤ 1 := by
  unfold landing
  exact ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_two_pow)

/-- The cover price of a fresh digest: landing times the probability that a uniform view is covered. -/
noncomputable def price (disclosed : Multiset View) : ℝ≥0∞ :=
  landing * freshAvg Finset.univ fun target => witness target disclosed

theorem price_mono : Monotone' price :=
  mono_const_mul (mono_freshAvg' _ fun target => witness_mono target) _

theorem price_le_landing (disclosed : Multiset View) : price disclosed ≤ landing := by
  unfold price
  calc landing * freshAvg Finset.univ (fun target => witness target disclosed)
      ≤ landing * freshAvg Finset.univ (fun _ => (1 : ℝ≥0∞)) :=
        mul_le_mul_right (freshAvg_mono _ fun t _ => witness_le_one t disclosed) _
    _ = landing := by rw [freshAvg_const _ Finset.univ_nonempty, mul_one]

theorem price_ne_top (disclosed : Multiset View) : price disclosed ≠ ⊤ :=
  ne_top_of_le_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top landing_le_one) (price_le_landing disclosed)

theorem excess_mono {V : Type} {g : Multiset V → ℝ≥0∞} (hmono : Monotone' g) (b : ℝ≥0∞) :
    Monotone' fun d => g d - b := fun _ _ hle => tsub_le_tsub_right (hmono _ _ hle) b

end FORS.Security.ForsPrice
end

/-! ## Position -/
@[expose] public section

/-! Finite structural positions and their exact serialized addresses. The position type deliberately
overapproximates the single retained subtree; pruning selects the positions that are actually
prepared. FORS positions are the leaves (the hash of a secret), the nodes of every tree of every
instance, the roots of a tree being `fnode` at the last level, and every instance's public key
`froots`, the hash `T_k` of its roots. -/

namespace FORS

variable [Params]

/-- The two natural-number fields of a tree node fit its address: the height below `1024`, the index
below `2^32`. -/
def HashDomain.InRange : HashDomain → Prop
  | .node _ _ level nodeIdx => level < 1024 ∧ nodeIdx < 2 ^ 32
  | _ => True

/-- A hash domain's kind, which its type names (`kindOfType`): the FORS leaves and nodes share one. -/
def HashDomain.kind : HashDomain → Nat
  | .chain .. => 0
  | .leaf .. => 1
  | .node .. => 2
  | .encoding .. => 5
  | .forsLeaf .. => 3
  | .forsNode .. => 3
  | .forsRoots .. => 4

/-- The kind a type names: the escape `10` that of `3`, the encoding's `7` the kind `5`. -/
def kindOfType (t : Nat) : Nat :=
  if t = 10 then 3 else if t = 7 then 5 else t


namespace Security

/-- A table of FORS secrets, by instance, tree and leaf. -/
abbrev ForsSecrets := Index → FTree → FLeaf → Digest

/-- Each hash domain's address has a type of its kind. -/
theorem hashDomainFields_kind (d : HashDomain) :
    ∃ t, (hashDomainFields d).type = BitVec.ofNat 8 t ∧ t < 256 ∧ kindOfType t = d.kind := by
  cases d <;> simp only [hashDomainFields, keyFields_type, forsFields_type, makeAdrs_type,
    HashDomain.kind]
  · exact ⟨0, rfl, by decide, by decide⟩
  · exact ⟨1, rfl, by decide, by decide⟩
  · exact ⟨2, rfl, by decide, by decide⟩
  · exact ⟨7, rfl, by decide, by decide⟩
  · rcases forsNodeFields_type _ _ _ _ with h | h <;> rw [h] <;> exact ⟨_, rfl, by decide, by decide⟩
  · rcases forsNodeFields_type _ _ _ _ with h | h <;> rw [h] <;> exact ⟨_, rfl, by decide, by decide⟩
  · exact ⟨4, rfl, by decide, by decide⟩

/-- Hash domains of different kinds have addresses of different types. -/
theorem type_ne_of_kind_ne {d d' : HashDomain} (h : d.kind ≠ d'.kind) :
    (hashDomainFields d).type ≠ (hashDomainFields d').type := by
  obtain ⟨t, h1, ht, hk⟩ := hashDomainFields_kind d
  obtain ⟨t', h2, ht', hk'⟩ := hashDomainFields_kind d'
  intro heq
  rw [h1, h2] at heq
  have := ofNat_inj_of_lt (w := 8) ht ht' heq
  subst this
  exact h (hk.symm.trans hk')

/-- No wrapping or domain ambiguity occurs at an in-range verification address: the address
determines the domain. -/
theorem hashFields_injective {left right : HashDomain} (hl : HashDomain.InRange left)
    (hr : HashDomain.InRange right) (heq : hashDomainFields left = hashDomainFields right) : left = right := by
  have hkind : left.kind = right.kind := by
    obtain ⟨t, h1, ht, hk⟩ := hashDomainFields_kind left
    obtain ⟨t', h2, ht', hk'⟩ := hashDomainFields_kind right
    have htt : t = t' := ofNat_inj_of_lt (w := 8) ht ht' (h1 ▸ h2 ▸ congrArg Adrs.type heq)
    rw [← hk, ← hk', htt]
  have := Params.forsHeight_le
  cases left <;> cases right <;> simp only [HashDomain.kind] at hkind <;> (try omega)
  case chain.chain lay tree leaf chain step lay' tree' leaf' chain' step' =>
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := keyFields_inj (by decide) (by decide)
      (chain.isLt.trans (by decide)) (chain'.isLt.trans (by decide))
      (step.isLt.trans (by decide)) (step'.isLt.trans (by decide)) heq
    cases h1; cases h2; cases h3; cases Fin.ext h5; cases Fin.ext h6; rfl
  case leaf.leaf lay tree leaf lay' tree' leaf' =>
    obtain ⟨h1, h2, h3, -⟩ := keyFields_inj (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) heq
    cases h1; cases h2; cases h3; rfl
  case node.node lay tree level n lay' tree' level' n' =>
    have hlb := layerByte_lt_four lay
    have hlb' := layerByte_lt_four lay'
    have htr := tree_lt_two_pow_28 tree
    have htr' := tree_lt_two_pow_28 tree'
    obtain ⟨h1, h2, -, -, h3, h4⟩ := makeAdrs_inj (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (hl.1.trans (by decide))
      (hr.1.trans (by decide)) hl.2 hr.2 heq
    cases layerByte_injective h1; cases Fin.ext h2; cases h3; cases h4; rfl
  case encoding.encoding lay tree leaf lay' tree' leaf' =>
    obtain ⟨h1, h2, h3, -⟩ := keyFields_inj (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) heq
    cases h1; cases h2; cases h3; rfl
  case forsLeaf.forsLeaf index κ leaf index' κ' leaf' =>
    obtain ⟨h1, h2, -, h4⟩ := forsNodeFields_inj (Nat.zero_le _) (Nat.zero_le _) leaf.isLt
      leaf'.isLt heq
    cases h1; cases h2; cases Fin.ext h4; rfl
  case forsLeaf.forsNode index κ leaf index' κ' level' node' =>
    have := level'.isLt
    have := (forsNodeFields_inj (Nat.zero_le _) (by omega) leaf.isLt node'.isLt heq).2.2.1
    omega
  case forsNode.forsLeaf index κ level node index' κ' leaf' =>
    have := level.isLt
    have := (forsNodeFields_inj (by omega) (Nat.zero_le _) node.isLt leaf'.isLt heq).2.2.1
    omega
  case forsNode.forsNode index κ level node index' κ' level' node' =>
    have := level.isLt; have := level'.isLt
    obtain ⟨h1, h2, h3, h4⟩ := forsNodeFields_inj (by omega) (by omega) node.isLt node'.isLt heq
    cases h1; cases h2; cases Fin.ext (show level.val = level'.val by omega); cases Fin.ext h4; rfl
  case forsRoots.forsRoots index index' =>
    cases (forsFields_inj (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      heq).1
    rfl

/-- A structural position of the honest key. A `node` at `level` is the node of actual level
`level + 1`, the leaves being the `leaf` positions; likewise for FORS's `fnode` (over the FORS leaves
`fleaf`), and `froots` is the FORS public key over the roots of the instance's trees. -/
inductive Position where
  | chain (lay : Layer) (tree : TreeIndex) (leafIdx : LeafIndex) (chainIdx : ChainIndex)
      (step : ChainStep)
  | leaf (lay : Layer) (tree : TreeIndex) (leafIdx : LeafIndex)
  | node (lay : Layer) (tree : TreeIndex) (level : Fin maxLayerHeight) (nodeIdx : LeafIndex)
  | fleaf (index : Index) (κ : FTree) (leaf : FLeaf)
  | fnode (index : Index) (κ : FTree) (level : FLevel) (node : FLeaf)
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
    (Finset.univ.image fun x : Index × FTree × FLevel × FLeaf => Position.fnode x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
    (Finset.univ.image Position.froots)
  complete p := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    cases p
    · exact .inl (.inl (.inl (.inl (.inl ⟨(_, _, _, _, _), rfl⟩))))
    · exact .inl (.inl (.inl (.inl (.inr ⟨(_, _, _), rfl⟩))))
    · exact .inl (.inl (.inl (.inr ⟨(_, _, _, _), rfl⟩)))
    · exact .inl (.inl (.inr ⟨(_, _, _), rfl⟩))
    · exact .inl (.inr ⟨(_, _, _, _), rfl⟩)
    · exact .inr ⟨_, rfl⟩

namespace Position

/-- The hash domain a position is hashed at. -/
def domain : Position → HashDomain
  | .chain lay tree leafIdx chainIdx step => HashDomain.chain lay tree leafIdx chainIdx step
  | .leaf lay tree leafIdx => HashDomain.leaf lay tree leafIdx
  | .node lay tree level nodeIdx => HashDomain.node lay tree (level.val + 1) nodeIdx.val
  | .fleaf index κ lf => HashDomain.forsLeaf index κ lf
  | .fnode index κ level nd => HashDomain.forsNode index κ level nd
  | .froots index => HashDomain.forsRoots index

theorem domain_inRange (p : Position) : HashDomain.InRange p.domain := by
  cases p with
  | node lay tree level nodeIdx =>
      have hlevel := level.isLt
      have hmax := maxLayerHeight_le
      have hh := totalHeight_le_28
      show level.val + 1 < 1024 ∧ nodeIdx.val < 2 ^ 32
      exact ⟨by omega, leaf_lt_two_pow_32 nodeIdx⟩
  | _ => exact (trivial : True)

theorem domain_injective {p q : Position} (h : p.domain = q.domain) : p = q := by
  cases p <;> cases q <;> simp only [domain] at h <;> simp_all [Fin.ext_iff]

/-- The last chain step, the one whose answer is the chain's endpoint. -/
def lastChainStep : ChainStep := ⟨chainLength - 2, by have := (show 2 ≤ chainLength by decide); omega⟩

/-- The level of a FORS tree's root, as an `fnode` level. -/
def rootLevel : FLevel := ⟨forsHeight - 1, by have := Params.forsHeight_ge; omega⟩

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
      if hidx : 2 * nd.val + 1 < 2 ^ forsHeight then
        if hlevel : 0 < level.val then
          [.fnode index κ ⟨level.val - 1, by omega⟩ ⟨2 * nd.val, by omega⟩,
            .fnode index κ ⟨level.val - 1, by omega⟩ ⟨2 * nd.val + 1, by omega⟩]
        else
          [.fleaf index κ ⟨2 * nd.val, by omega⟩, .fleaf index κ ⟨2 * nd.val + 1, by omega⟩]
      else []
  | .froots index => List.ofFn fun κ : FTree => .fnode index κ rootLevel ⟨0, Nat.two_pow_pos _⟩

/-! ### Depth and separated addresses

A position's children are strictly below it, and distinct positions have distinct serialized
inputs. -/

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
      have := (show 2 ≤ chainLength by decide)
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
      split at hmem
      · split at hmem <;> rcases List.mem_pair.mp hmem with h | h <;> subst h <;>
          simp only [depth] <;> omega
      · simp at hmem
  | froots index =>
      simp only [children, List.mem_ofFn] at hmem
      obtain ⟨κ, rfl⟩ := hmem
      have := Params.forsHeight_ge
      simp only [depth, rootLevel]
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
end FORS
end
