module

public import LeanSphincs.Proof.Scheme.Table

@[expose] public section

/-! Facts about the specification: the definitions that only the proofs use, the randomizer walk
(`walk_add_ne`), and the bounds that the parameters (`Params`) give. -/

namespace leanSphincs

variable [Params]

/-! ### Definitions of the proofs -/

/-- The output bytes `n` to 31, which a truncated hash does not read, zero-extended to `n` bytes. -/
def upperHash (output : HashOutput) : Digest :=
  output.extractLsb' digestBits digestBits

/-- The layer `k` steps above the bottom one: the order of the layers in a signature. -/
def layerUp (k : Nat) : Layer := ⟨numLayers - 1 - k, by have := Params.numLayers_pos; omega⟩

/-- A leaf in the kept part of a layer's tree (below the top layer, any leaf). -/
def Kept (lay : Layer) (leaf : LeafIndex) : Prop :=
  leaf.val / 2 ^ keptHeight lay = 0

namespace Concrete

/-- A WOTS+C key of the hypertree: its layer, its tree and its leaf in that tree. -/
abbrev OtsKey := Layer × TreeIndex × LeafIndex

/-- The key of layer `lay` on the path of `index`. -/
def keyAt (index : Index) (lay : Layer) : OtsKey := (lay, treeIndexAt index lay, leafIndexAt index lay)

end Concrete

namespace Seeded

open Concrete

variable {m : Type → Type} [Monad m] [HasQuery HashSpec m] [HasQuery ShakeCallSpec m]

/-- The start of one chain of a one-time key: its part of the derivation of the key. -/
def otsStart (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex)
    (leaf : LeafIndex) (chainIdx : ChainIndex) (seed : MasterSeed) : m Digest := do
  let output ← deriveSecrets .chains parameter (.ots lay tree leaf) seed
  return secretOf chainIdx.val output

/-- The secret of one FORS leaf: its part of the derivation of its tree. -/
def forsSecret (parameter : PublicParameter) (index : Index) (κ : FTree) (leaf : FLeaf)
    (seed : MasterSeed) : m Digest := do
  let output ← deriveSecrets .leaves parameter (.fors index κ) seed
  return secretOf leaf.val output

/-- Assemble the signature once a randomizer lands: the digest, the FORS opening and the layers. -/
def finishSign [ShakeTable] (sk : SecretKey) (message : Message) (randomness : Randomness) :
    OracleComp HashSpec (Option Signature) := do
  let digest ← messageDigest sk.parameter sk.root message randomness
  let index := digestIndex digest
  let opening ← forsOpen sk.parameter index (digestLeaves digest) sk.seed
  let some layers ← sequenceLayers (fun lay => signLayer sk index lay) | return none
  return some ⟨randomness, opening, layers⟩

end Seeded

theorem two_pow_digestBits_real : (2 : ℝ) ^ digestBits = 2 * 2 ^ (digestBits - 1) := by
  exact_mod_cast two_pow_digestBits

/-! ### The randomizer walk -/

/-- The randomizer `j` steps after `y` is not `y`, for `0 < j < 2^digestBits`. -/
theorem walk_add_ne (y : Randomness) (j : Nat) (h0 : 0 < j) (hj : j < 2 ^ digestBits) :
    y + (j : Randomness) ≠ y := by
  intro h
  have hzero : (j : Randomness) = 0 := by linear_combination h
  have h2 := congrArg BitVec.toNat hzero
  rw [BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at h2
  exact Nat.pos_iff_ne_zero.mp h0 h2

/-! ### Bounds of the parameters -/

theorem ofNat_inj_of_lt' {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : BitVec.ofNat w a = BitVec.ofNat w b) : a = b := by
  have htoNat := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htoNat

theorem totalHeight_le_34 : totalHeight ≤ 34 := Params.totalHeight_le

theorem subtreeHeight_le_total : subtreeHeight ≤ totalHeight := Params.subtreeHeight_le

theorem numLayers_pos : 0 < numLayers := Params.numLayers_pos

theorem two_pow_totalHeight_le : 2 ^ totalHeight ≤ 2 ^ 34 :=
  Nat.pow_le_pow_right (by decide) totalHeight_le_34

theorem maxLayerHeight_le : maxLayerHeight ≤ totalHeight := Nat.sub_le _ _

theorem maxLayerHeight_le_32 : maxLayerHeight ≤ 32 := by
  have := Params.topHeight_le
  unfold maxLayerHeight
  omega

theorem lowerHeight_le_max : lowerHeight ≤ maxLayerHeight := by
  have h1 := Params.lower_le
  have h2 := Params.numLayers_pos
  unfold maxLayerHeight
  have : lowerHeight * numLayers = lowerHeight * (numLayers - 1) + lowerHeight := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

theorem lowerHeight_pos : 0 < lowerHeight := lt_of_lt_of_le (by decide) Params.lowerHeight_ge

theorem maxLayerHeight_pos : 0 < maxLayerHeight :=
  lt_of_lt_of_le lowerHeight_pos lowerHeight_le_max

theorem messageDigestBits_le : messageDigestBits ≤ hashOutputBits * digestCalls := by
  unfold digestCalls hashOutputBits messageDigestBits
  have h := Nat.div_add_mod (digestBytes + 31) 32
  have h2 := Nat.mod_lt (digestBytes + 31) (by decide : 0 < 32)
  omega

theorem forsHeight_pos : 0 < forsHeight := lt_of_lt_of_le (by decide) Params.forsHeight_ge

theorem numLayers_le : numLayers ≤ 6 := by
  have h1 := Params.lower_le
  have := totalHeight_le_34
  have h2 : 5 * numLayers ≤ lowerHeight * numLayers := Nat.mul_le_mul_right numLayers Params.lowerHeight_ge
  omega

theorem leaf_lt_two_pow_32 (leaf : LeafIndex) : leaf.val < 2 ^ 32 :=
  lt_of_lt_of_le leaf.isLt (Nat.pow_le_pow_right (by decide) maxLayerHeight_le_32)

theorem layerAddress_lt (lay : Layer) : layerAddress lay < 2 ^ 8 := by
  have := numLayers_le
  unfold layerAddress
  omega

theorem layerAddress_injective {lay lay' : Layer} (h : layerAddress lay = layerAddress lay') :
    lay = lay' := by
  have := lay.isLt; have := lay'.isLt
  unfold layerAddress at h
  exact Fin.ext (by omega)

theorem layerAddress_ofNat_injective {lay lay' : Layer}
    (h : BitVec.ofNat 8 (layerAddress lay) = BitVec.ofNat 8 (layerAddress lay')) : lay = lay' :=
  layerAddress_injective (ofNat_inj_of_lt' (layerAddress_lt lay) (layerAddress_lt lay') h)

theorem tree_ofNat_injective {tree tree' : TreeIndex}
    (h : BitVec.ofNat 64 tree.val = BitVec.ofNat 64 tree'.val) : tree = tree' :=
  Fin.ext (ofNat_inj_of_lt' (tree.isLt.trans_le (two_pow_totalHeight_le.trans (by decide)))
    (tree'.isLt.trans_le (two_pow_totalHeight_le.trans (by decide))) h)

theorem leaf_ofNat_injective {leaf leaf' : LeafIndex}
    (h : BitVec.ofNat 32 leaf.val = BitVec.ofNat 32 leaf'.val) : leaf = leaf' :=
  Fin.ext (ofNat_inj_of_lt' (leaf_lt_two_pow_32 leaf) (leaf_lt_two_pow_32 leaf') h)

theorem instance_injective {index index' : Index} (htree : instanceTree index = instanceTree index')
    (hkeypair : instanceKeypair index = instanceKeypair index') : index = index' := by
  have ht := congrArg Fin.val htree
  have hk := congrArg Fin.val hkeypair
  simp only [instanceTree, instanceKeypair] at ht hk
  apply Fin.ext
  rw [← Nat.div_add_mod index.val (2 ^ layerHeight bottomLayer),
    ← Nat.div_add_mod index'.val (2 ^ layerHeight bottomLayer), ht, hk]

end leanSphincs
