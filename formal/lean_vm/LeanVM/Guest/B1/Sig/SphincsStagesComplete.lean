/-
  LeanVM.Guest.B1.Sig.SphincsStagesComplete

  EthLib's leanSPHINCS verification of an honest signature, stage by stage over the cells
  `verify_sig_lean_sphincs`'s completeness computes: the digest's number, the FORS key's cell, each
  layer's encoding, leaf and root.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsBridge
public import LeanVM.Guest.B1.Sig.SphincsCompleteBlocks
public import LeanVM.Guest.B1.Sig.SphincsSoundHt
public import LeanVM.Guest.Data.NameStrings

/-!
# An honest signature's stages over cells

For a public key `pk`, a message `m` and a signature `sig`:

* `msgLo m`, `msgHi m`: the claim's two message cells; `digestT pk m sig`: the digest's number,
  `sDigestOf_eq`: EthLib's digest is `digestOf` of it;
* `forsSecretCell`, `forsSibCell`, `layerSibCell`: the signature's openings and paths as cells;
  `forsKeyCell`, `sForsKeyOf_eq`: the FORS key is the bytes of `T_k` of the roots' cells;
* `sigLayer sig l`: the signature of layer `l`;
* `layer_cells`: a layer reaching `r` from the bytes of a cell `S` has a codeword as its encoding,
  and `r` is the bytes of `pFold` of `pNodeE` from the leaf's cell (`wotsLeafOf`); `layer_call`:
  the call relation holds of that layer's `sp_wots` call under `SpWotsCalls`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (eOfNat)
open EthLib.Cryptography.Sphincs (PublicKey Signature LayerSignature Layer OtsKey TreeOpening
  digestIndex digestLeaves)
open EthLib.Cryptography.Sphincs.Constants (FORS_TREES FORS_HEIGHT)

@[expose] public section

/-! ## The digest -/

/-- The claim's low message cell. -/
def msgLo (m : HashSig.Message) : E := cellOf128 (m.extractLsb' 0 128)
/-- The claim's high message cell. -/
def msgHi (m : HashSig.Message) : E := cellOf128 (m.extractLsb' 128 128)

/-- **The digest's number** of a signature: `H_msg`'s, on the cells of its randomizer, the key and
the message. -/
def digestT (pk : PublicKey) (m : HashSig.Message) (sig : Signature) : Nat :=
  hmsgT (dc sig.randomizer) (dc pk.pkSeed) (dc pk.root) m.toNat

theorem digestT_lt (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    digestT pk m sig < 2 ^ 272 :=
  hmsgNat_lt _ _

/-- **EthLib's message digest is `digestOf` of the digest's number.** -/
theorem sDigestOf_eq (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    sDigestOf pk m sig = digestOf (digestT pk m sig) := by
  have h := hmsgDigest_cells (dc sig.randomizer) (dc pk.pkSeed) (dc pk.root) m
  have hR : sd (dc sig.randomizer) = sig.randomizer := sd_dc _
  rw [sd_dc, sd_dc] at h
  exact (congrArg (fun R => (EthLib.Cryptography.Sphincs.hMsg sH R pk.pkSeed pk.root
    (LeanSphincs.bytesOfBits 32 m)).run) hR).symm.trans h

/-- The digest's index, as EthLib reads it. -/
abbrev digestIdx (pk : PublicKey) (m : HashSig.Message) (sig : Signature) : Nat :=
  digestIndex (sDigestOf pk m sig)

theorem treeOf_idx (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (l : Layer) :
    (OtsKey.ofIndex l (digestIdx pk m sig)).tree = layerTreeN (digestT pk m sig) l.toNat := by
  rw [digestIdx, sDigestOf_eq]; exact ofIndex_tree_digest _ l

theorem leafOf_idx (pk : PublicKey) (m : HashSig.Message) (sig : Signature) (l : Layer) :
    (OtsKey.ofIndex l (digestIdx pk m sig)).leaf = layerLeafN (digestT pk m sig) l.toNat := by
  rw [digestIdx, sDigestOf_eq]; exact ofIndex_leaf_digest _ l

/-! ## FORS -/

/-- FORS tree `c`'s opened secret, as a cell. -/
def forsSecretCell (sig : Signature) (c : Nat) : E :=
  if h : c < FORS_TREES then dc (sig.fors[c]'h).secret else 0

/-- FORS tree `c`'s sibling at height `z`, as a cell. -/
def forsSibCell (sig : Signature) (c z : Nat) : E :=
  if h : c < FORS_TREES then
    (if hz : z < FORS_HEIGHT then dc ((sig.fors[c]'h).path[z]'hz) else 0)
  else 0

/-- **The FORS key's cell**: `T_k` of `PK.seed`, the bottom key's `A0`, `FORS_ROOTS` and the roots
the openings reach at the digest's leaves. -/
def forsKeyCell (pk : PublicKey) (m : HashSig.Message) (sig : Signature) : E :=
  (hcell ([dc pk.pkSeed, adrsCell0 0 (layerTreeN (digestT pk m sig) 0),
    adrsCell1 4 (layerLeafN (digestT pk m sig) 0) 0 0] ++
    List.ofFn fun c : Fin FORS_TREES =>
      forsRootCell (dc pk.pkSeed) (adrsCell0 0 (layerTreeN (digestT pk m sig) 0))
        (layerLeafN (digestT pk m sig) 0) c.val (forsLeafN (digestT pk m sig) c.val)
        (forsSecretCell sig c.val) (forsSibCell sig c.val))).1

/-- A FORS opening is its secret and its path, read entry by entry. -/
theorem treeOpening_eta (o : TreeOpening) :
    o = ⟨o.secret, Vector.ofFn fun k : Fin FORS_HEIGHT => o.path[k]⟩ := by
  obtain ⟨s, p⟩ := o
  simp

/-- A signature's FORS opening `c` is the bytes of its cells. -/
theorem forsOpening_cells (sig : Signature) (c : Fin FORS_TREES) :
    sig.fors[c] = ⟨sd (forsSecretCell sig c.val),
      Vector.ofFn fun k : Fin FORS_HEIGHT => sd (forsSibCell sig c.val k.val)⟩ := by
  have hc : c.val < FORS_TREES := c.isLt
  rw [treeOpening_eta sig.fors[c]]
  simp only [forsSecretCell, forsSibCell, hc, ↓reduceDIte, Fin.getElem_fin, sd_dc, Fin.is_lt]

/-- **EthLib's FORS key is the bytes of the FORS key cell.** -/
theorem sForsKeyOf_eq (pk : PublicKey) (m : HashSig.Message) (sig : Signature) :
    sForsKeyOf pk m sig = sd (forsKeyCell pk m sig) := by
  have h := forsRecover_cellsS (dc pk.pkSeed) (digestIdx pk m sig)
    (digestLeaves (sDigestOf pk m sig)) sig.fors (forsSecretCell sig) (forsSibCell sig)
    (forsOpening_cells sig)
  rw [sd_dc] at h
  rw [sForsKeyOf, h, forsKeyCell, treeOf_idx, leafOf_idx]
  simp only [sDigestOf_eq, digestLeaves_digestOf]
  rfl

/-! ## The layers -/

/-- The signature of layer `l`. -/
def sigLayer (sig : Signature) : (l : Layer) → LayerSignature l
  | .bottom => sig.bottom
  | .middle => sig.middle
  | .top => sig.top

/-- A layer's path, as cells. -/
def layerSibCell {l : Layer} (ls : LayerSignature l) (z : Nat) : E :=
  if hz : z < l.height then dc (ls.path[z]'hz) else 0

/-- The encoding's digest cell of layer `l`'s key, signing the bytes of `S`. -/
def layerEnc (pk : PublicKey) (idx : Nat) {l : Layer} (ls : LayerSignature l) (S : E) : E :=
  encDigestCell (dc pk.pkSeed) (adrsCell0 l.toNat (OtsKey.ofIndex l idx).tree)
    (adrsCell1 7 (OtsKey.ofIndex l idx).leaf 0 0) S (eOfNat (beWordAt 0 ls.counter.toNat))

/-- The leaf layer `l`'s key recovers, signing the bytes of `S`. -/
def layerLeaf (pk : PublicKey) (idx : Nat) {l : Layer} (ls : LayerSignature l) (S : E) :
    EthLib.Cryptography.Sphincs.Digest :=
  wotsLeafOf pk.pkSeed (OtsKey.ofIndex l idx) (sd (layerEnc pk idx ls S)) ls.chainValues

/-- The root layer `l` reaches, signing the bytes of `S`, as a cell. -/
def layerRootCell (pk : PublicKey) (idx : Nat) {l : Layer} (ls : LayerSignature l) (S : E) : E :=
  pFold (pNodeE (dc pk.pkSeed) (adrsCell0 l.toNat (OtsKey.ofIndex l idx).tree)
    (OtsKey.ofIndex l idx).leaf (layerSibCell ls)) l.height (dc (layerLeaf pk idx ls S))

/-- **A layer over cells**: reaching `r` from the bytes of `S`, its encoding is a codeword, and
`r` is the bytes of its root cell. -/
theorem layer_cells {pk : PublicKey} {idx : Nat} {l : Layer} {ls : LayerSignature l} {S : E}
    {r : EthLib.Cryptography.Sphincs.Digest} (h : LayerReaches pk.pkSeed idx l ls (sd S) r) :
    CodewordDigest (sd (layerEnc pk idx ls S)) ∧ r = sd (layerRootCell pk idx ls S) := by
  unfold LayerReaches at h
  rw [EthLib.Cryptography.Sphincs.layerRoot_run, ← sd_dc pk.pkSeed, otsLeaf_cellsS,
    ofIndex_layer] at h
  change Option.map _ (if CodewordDigest (sd (layerEnc pk idx ls S)) then
    some (wotsLeafOf (sd (dc pk.pkSeed)) _ (sd (layerEnc pk idx ls S)) ls.chainValues)
    else none) = some r at h
  split_ifs at h with hV
  · refine ⟨hV, ?_⟩
    simp only [Option.map_some, Option.some.injEq] at h
    have hl : wotsLeafOf (sd (dc pk.pkSeed)) (OtsKey.ofIndex l idx) (sd (layerEnc pk idx ls S))
        ls.chainValues = sd (dc (layerLeaf pk idx ls S)) := by
      rw [sd_dc, sd_dc]; rfl
    have hp : ls.path = Vector.ofFn fun k : Fin l.height => sd (layerSibCell ls k.val) := by
      ext k hk
      simp only [layerSibCell, hk, ↓reduceDIte, Vector.getElem_ofFn, sd_dc]
    have he : (OtsKey.ofIndex l idx).leaf < 2 ^ 10 :=
      lt_of_lt_of_le (EthLib.Cryptography.Sphincs.OtsKey.ofIndex_leaf_lt l idx)
        (Nat.pow_le_pow_right (by norm_num) (EthLib.Cryptography.Sphincs.Layer.height_le l))
    rw [← h, hl, hp, fold_cellsS _ _ _ _ he]
    rfl
  · simp at h

/-- **Layer `l`'s call of `sp_wots` holds** under `SpWotsCalls`: on `PK.seed`, the key's address
cells and its encoding's digest cell, returning its leaf's cell. -/
theorem layer_call {C : CallRel} (hC : SpWotsCalls C) {pk : PublicKey} {idx : Nat} {l : Layer}
    {ls : LayerSignature l} {S : E} (hV : CodewordDigest (sd (layerEnc pk idx ls S))) :
    C fn_idx% «sp_wots» [dc pk.pkSeed, adrsCell0 l.toNat (OtsKey.ofIndex l idx).tree,
      adrsCell1 0 (OtsKey.ofIndex l idx).leaf 0 0, layerEnc pk idx ls S]
      [dc (layerLeaf pk idx ls S)] := by
  have h := hC pk.pkSeed (OtsKey.ofIndex l idx) (sd (layerEnc pk idx ls S)) ls.chainValues hV
  rw [dc_sd] at h
  exact h

/-- `WOTS_ENC` added to a key pair's `A1`. -/
theorem adrsCell1_enc (kp : Nat) : adrsCell1 0 kp 0 0 + lit (7 * 2 ^ 24) = adrsCell1 7 kp 0 0 := by
  rw [lit_of_lt (by norm_num)]
  exact adrsCell1_add_type (by norm_num)

end
end LeanVM.Guest.B1.Sig
