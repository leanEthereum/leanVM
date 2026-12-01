/-
  LeanVM.Guest.B1.Sig.SphincsBridgeCells

  EthLib's leanSPHINCS verification stages over the guest's cells: a tree's fold, a FORS tree's
  root, the FORS key and a one-time leaf.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHash
public import LeanVM.Guest.B1.Sig.SphincsSoundPath
public import LeanVM.Guest.B1.Sig.SphincsCompleteSpec
public import EthLib.Cryptography.Proofs.Sphincs.Fors
public import EthLib.Cryptography.Proofs.Sphincs.Ots

open EthLib.Cryptography.Hash.Keccak (keccak256ToLanes)

/-!
# leanSPHINCS's stages over cells

EthLib's tweakable hash of digests that are cells is the first cell of the guest's `hcell`
(`thS_cells`), so its climbs are folds of cells:

* `pathAdr_eqC`: a path node's address cell (`pathAdr`, type `TREE`) is `adrsCell1 2 0 h i`;
* `climb_cellsS`: `Merkle.climb` of a node hash that is a cell node at every level is `pFold` of
  those nodes;
* `nodeHash_cellsS`, `fold_cellsS`: a tree's node hash, and its `fold`, `pFold` of `pNodeE` at the
  tree's `A0`;
* `forsAdrCell`, `forsLeafCell`, `forsNodeCell`, `forsRootCell`: FORS tree `c`'s addresses
  (`FORS_TREE`, at the bottom key's leaf `kp`, height `z`, index `c·2^(10-z) + s >>> z`), its leaf
  hashed from its secret and its nodes; `forsLeafHash_cellsS`, `forsNodeHash_cellsS`,
  `treeRecover_cellsS`, `forsRecover_cellsS`: `forsLeafHash`, `forsNodeHash`, `treeRecover` and
  `forsRecover` (`T_k` at `FORS_ROOTS`) over cells;
* `encDigestCell`, `encode_cellsS`, `otsLeaf_cellsS`: `encode`'s digest is the first cell of the
  hash of the 68 bytes of `[P, A0, A1_enc, M, counter]`, and `otsLeaf` is `wotsLeafOf` when that
  digest is a codeword, nothing otherwise.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open EthLib.Cryptography.Sphincs (Layer OtsKey TreeOpening nodeHash fold forsLeafHash forsNodeHash
  treeRecover forsRecover forsPkFromRoots encode otsLeaf codeword? digits)
open EthLib.Cryptography.Sphincs.Constants (FORS_TREES FORS_HEIGHT TARGET_SUM)

@[expose] public section

/-! ## Folds -/

/-- **A path node's address cell**: type `TREE`, height `h`, index `i`. -/
theorem pathAdr_eqC {h i : Nat} (hh : h < 256) (hi : i < 2 ^ 16) : pathAdr h i = adrsCell1 2 0 h i := by
  have ha : a1Hi h i < 2 ^ 64 := by unfold a1Hi; omega
  have e : pathAdr h i = lit (2 * 2 ^ 24 + 2 ^ 64 * a1Hi h i) := by
    rw [pathAdr, lit]; congr 1 <;> omega
  rw [e, lit_eq _ (by omega), adrsCell1_eq]
  congr 1
  simp only [adrsNat1, beWordAt_zero_of_lt (show 2 < 256 by norm_num), beWordAt_of_zero,
    beWordAt_two_of_lt hh, beWordAt_three_of_lt_pow16 hi, a1Hi]
  omega

/-- Folds agree when their nodes agree on the levels folded. -/
theorem pFold_congr_lt (f g : Nat → E → E) : ∀ (n : Nat) (x : E), (∀ l < n, f l = g l) →
    pFold f n x = pFold g n x
  | 0, _, _ => rfl
  | n + 1, x, h => by
      rw [pFold, pFold, h n (by omega), pFold_congr_lt f g n x fun l hl => h l (by omega)]

/-- **A climb over cells**: when the node hash at level `l + 1` of the path of `e`, on the pair of
the held cell `v` and the sibling `sib l` in the order of bit `l`, is the cell `node l v`, the climb
from `x` with the siblings is `pFold node`. -/
theorem climb_cellsS
    {hash : EthLib.Cryptography.Merkle.Position → EthLib.Cryptography.Sphincs.Digest →
      EthLib.Cryptography.Sphincs.Digest → Id EthLib.Cryptography.Sphincs.Digest}
    {e : Nat} (node : Nat → E → E) (sib : Nat → E) (n : Nat)
    (hnode : ∀ l < n, ∀ v, (hash ⟨l + 1, e / 2 ^ (l + 1)⟩ (sd (mPair (e.testBit l) v (sib l)).1)
      (sd (mPair (e.testBit l) v (sib l)).2)).run = sd (node l v)) (x : E) :
    (EthLib.Cryptography.Merkle.climb hash ⟨0, e⟩ (sd x)
        (List.ofFn fun k : Fin n => sd (sib k.val))).run = sd (pFold node n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [EthLib.Cryptography.Merkle.climb_ofFn_succ (hash := hash) e (fun k => sd (sib k)) n (sd x),
      Id.run_bind, ih fun l hl => hnode l (by omega), pFold, ← hnode n (by omega)]
    cases e.testBit n <;> rfl

/-- **A tree's node hash over cells**: at position `p` of tree `tree` of a layer. -/
theorem nodeHash_cellsS (pp l r : E) (layer : Layer) (tree : Nat)
    (p : EthLib.Cryptography.Merkle.Position) :
    (nodeHash sH (sd pp) layer tree p (sd l) (sd r)).run =
      sd (hcell [pp, adrsCell0 layer.toNat tree, adrsCell1 2 0 p.level p.index, l, r]).1 :=
  thS_cells (toList_adrs_cells .tree layer tree 0 p.level p.index) (data_pair l r)

/-- **A tree's fold over cells**: from the cell `x`, the siblings the cells `sib`, the fold of
tree `tree` of a layer from leaf `e` is `pFold` of `pNodeE` at the tree's `A0`. -/
theorem fold_cellsS (pp x : E) (layer : Layer) (tree : Nat) {e : Nat} (he : e < 2 ^ 10)
    (sib : Nat → E) :
    (fold sH (sd pp) layer tree e (sd x)
        (Vector.ofFn fun k : Fin layer.height => sd (sib k.val))).run =
      sd (pFold (pNodeE pp (adrsCell0 layer.toNat tree) e sib) layer.height x) := by
  refine (congrArg Id.run (EthLib.Cryptography.Sphincs.fold_ofFn (H := sH) (pkSeed := sd pp)
    (layer := layer) (tree := tree) e (sd x) fun k => sd (sib k))).trans ?_
  have h10 := EthLib.Cryptography.Sphincs.Layer.height_le layer
  refine climb_cellsS _ sib layer.height (fun l hl v => ?_) x
  have hi : e >>> (l + 1) < 2 ^ 16 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le he (by norm_num))
  rw [nodeHash_cellsS, pNodeE, pathAdr_eqC (by simp only [EthLib.Cryptography.Sphincs.Constants.TOP_HEIGHT] at h10; omega) hi,
    Nat.shiftRight_eq_div_pow]

/-! ## FORS -/

/-- FORS tree `c`'s address cell at height `z` on the path of leaf `s`, at the bottom key's leaf
`kp`: `FORS_TREE`, the height, the tree index `c·2^(10-z) + s >>> z`. -/
def forsAdrCell (kp c z s : Nat) : E := adrsCell1 3 kp z (c * 2 ^ (10 - z) + s >>> z)

/-- FORS tree `c`'s leaf `s` hashed from its secret's cell. -/
def forsLeafCell (pp a0 : E) (kp c s : Nat) (secret : E) : E :=
  (hcell [pp, a0, forsAdrCell kp c 0 s, secret]).1

/-- FORS tree `c`'s node at height `z + 1` on the path of leaf `s`, from the one at `z` and its
sibling. -/
def forsNodeCell (pp a0 : E) (kp c s : Nat) (sib : Nat → E) (z : Nat) (v : E) : E :=
  (hcell [pp, a0, forsAdrCell kp c (z + 1) s, (mPair (s.testBit z) v (sib z)).1,
    (mPair (s.testBit z) v (sib z)).2]).1

/-- FORS tree `c`'s root reached from leaf `s`'s secret and its siblings. -/
def forsRootCell (pp a0 : E) (kp c s : Nat) (secret : E) (sib : Nat → E) : E :=
  pFold (forsNodeCell pp a0 kp c s sib) 10 (forsLeafCell pp a0 kp c s secret)

/-- **A FORS leaf over cells**, at the address cells of the bottom key `K_0(idx)`. -/
theorem forsLeafHash_cellsS (pp secret : E) (idx : Nat) (c : Fin FORS_TREES) (s : Nat) :
    (forsLeafHash sH (sd pp) idx c s (sd secret)).run =
      sd (forsLeafCell pp (adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree)
        (OtsKey.ofIndex .bottom idx).leaf c.val s secret) := by
  rw [forsLeafCell, forsAdrCell, Nat.shiftRight_zero]
  exact thS_cells (toList_keyAdrs_cells .forsTree _ 0 _) (data_sd secret)

/-- **A FORS node over cells**: at height `z + 1` on the path of leaf `s`. -/
theorem forsNodeHash_cellsS (pp l r : E) (idx : Nat) (c : Fin FORS_TREES) (z s : Nat) :
    (forsNodeHash sH (sd pp) idx c ⟨z + 1, s / 2 ^ (z + 1)⟩ (sd l) (sd r)).run =
      sd (hcell [pp, adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree,
        forsAdrCell (OtsKey.ofIndex .bottom idx).leaf c.val (z + 1) s, l, r]).1 := by
  rw [forsAdrCell, Nat.shiftRight_eq_div_pow]
  exact thS_cells (toList_keyAdrs_cells .forsTree _ _ _) (data_pair l r)

/-- **A FORS tree's root over cells**: an opening whose secret and siblings are cells. -/
theorem treeRecover_cellsS (pp secret : E) (idx : Nat) (c : Fin FORS_TREES)
    (s : Fin (2 ^ FORS_HEIGHT)) (sib : Nat → E) :
    (treeRecover sH (sd pp) idx c s
        ⟨sd secret, Vector.ofFn fun k : Fin FORS_HEIGHT => sd (sib k.val)⟩).run =
      sd (forsRootCell pp (adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree)
        (OtsKey.ofIndex .bottom idx).leaf c.val s.val secret sib) := by
  refine (EthLib.Cryptography.Sphincs.treeRecover_ofFn (f := sF) (pkSeed := sd pp) (idx := idx)
    (kappa := c) s (sd secret) fun k => sd (sib k)).trans ?_
  rw [forsLeafHash_cellsS]
  exact climb_cellsS _ sib FORS_HEIGHT
    (fun l _ v => forsNodeHash_cellsS pp _ _ idx c l s.val) _

/-- **The FORS key over cells**: `T_k` (`FORS_ROOTS`) of the roots the openings reach, opening
`c` the secret `secret c` and the siblings `sib c`. -/
theorem forsRecover_cellsS (pp : E) (idx : Nat)
    (leaves : Vector (Fin (2 ^ FORS_HEIGHT)) FORS_TREES) (ops : Vector TreeOpening FORS_TREES)
    (secret : Nat → E) (sib : Nat → Nat → E)
    (hops : ∀ c : Fin FORS_TREES,
      ops[c] = ⟨sd (secret c.val), Vector.ofFn fun k : Fin FORS_HEIGHT => sd (sib c.val k.val)⟩) :
    (forsRecover sH (sd pp) idx leaves ops).run =
      sd (hcell ([pp, adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree,
        adrsCell1 4 (OtsKey.ofIndex .bottom idx).leaf 0 0] ++
        List.ofFn fun c : Fin FORS_TREES =>
          forsRootCell pp (adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree)
            (OtsKey.ofIndex .bottom idx).leaf c.val (leaves[c]).val (secret c.val)
            (sib c.val))).1 := by
  rw [EthLib.Cryptography.Sphincs.forsRecover_eq (roots := Vector.ofFn fun c : Fin FORS_TREES =>
      sd (forsRootCell pp (adrsCell0 0 (OtsKey.ofIndex .bottom idx).tree)
        (OtsKey.ofIndex .bottom idx).leaf c.val (leaves[c]).val (secret c.val) (sib c.val)))
    fun c => by rw [hops, treeRecover_cellsS]; simp only [Fin.getElem_fin, Vector.getElem_ofFn]]
  exact thS_cells (toList_keyAdrs_cells .forsRoots _ 0 0) (data_packDigests _)

/-! ## The one-time leaf -/

instance (d : EthLib.Cryptography.Sphincs.Digest) : Decidable (CodewordDigest d) :=
  inferInstanceAs (Decidable (_ = _))

/-- **The encoding's digest cell**: the first cell of the hash of the 68 bytes of `[P, A0, A1,
M, counter]`. -/
def encDigestCell (pp a0 a1 msg ctr : E) : E :=
  (digestHalves (keccak256ToLanes ⟨((cellsBytes [pp, a0, a1, msg, ctr]).take 68).toArray⟩)).1

/-- **The encoding over cells**: the counter's cell holds `BE_32(c)` reversed. -/
theorem encode_cellsS (pp msg : E) (key : OtsKey) (ctr : UInt32) :
    (encode sH (sd pp) key (sd msg) ctr).run =
      codeword? (sd (encDigestCell pp (adrsCell0 key.layer.toNat key.tree)
        (adrsCell1 7 key.leaf 0 0) msg (eOfNat (beWordAt 0 ctr.toNat)))) := by
  rw [EthLib.Cryptography.Sphincs.encode_run]
  exact congrArg codeword? (thS_encoding (toList_keyAdrs_cells .wotsEnc key 0 0) msg ctr)

/-- **The one-time leaf over cells**: the leaf `wotsLeafOf` the chain values recover when the
encoding's digest is a codeword, nothing otherwise. -/
theorem otsLeaf_cellsS (pp msg : E) (key : OtsKey) (ctr : UInt32)
    (values : Vector EthLib.Cryptography.Sphincs.Digest EthLib.Cryptography.Sphincs.Constants.V) :
    (otsLeaf sH (sd pp) key (sd msg) ctr values).run =
      if CodewordDigest (sd (encDigestCell pp (adrsCell0 key.layer.toNat key.tree)
          (adrsCell1 7 key.leaf 0 0) msg (eOfNat (beWordAt 0 ctr.toNat)))) then
        some (wotsLeafOf (sd pp) key (sd (encDigestCell pp (adrsCell0 key.layer.toNat key.tree)
          (adrsCell1 7 key.leaf 0 0) msg (eOfNat (beWordAt 0 ctr.toNat)))) values)
      else none := by
  rw [EthLib.Cryptography.Sphincs.otsLeaf_run, encode_cellsS]
  unfold codeword? CodewordDigest
  by_cases h : EthLib.Cryptography.Sphincs.Internal.digitSum (digits (sd (encDigestCell pp
    (adrsCell0 key.layer.toNat key.tree) (adrsCell1 7 key.leaf 0 0) msg
    (eOfNat (beWordAt 0 ctr.toNat))))) = TARGET_SUM
  · simp only [h, beq_self_eq_true, ↓reduceIte, Option.map_some]
    rfl
  · simp only [h, ↓reduceIte, Option.map_none, beq_iff_eq]

end
end LeanVM.Guest.B1.Sig
