module

public import NativeRustc.Sphincs.Digest
public import NativeRustc.Sphincs.Codeword
public import Native.Sphincs.LayerSpec

/-!
# The Rust functions are the statement's

Each function of `NativeRustc.Sphincs.Model` on the bytes of the statement's values (a digest `d`
as `le18s d`) is the statement's function of `Sphincs.Verification` over Keccak-f[1600]: `th` at an
address (`th_eq`, `th_adrs`), the key of an index (`ofIndex_tree`, `ofIndex_leaf`), a chain
(`chain_eq`), the encoding (`encoding_take`), the one-time leaf (`wotsLeaf_eq`), `path_fold`
(`pathFold_eq`), `tree_fold` (`treeFold_eq`) and FORS (`forsRecover_eq`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open _root_.Sphincs LeanVM.Protocol.KeccakHash NativeRustc.Keccak
  Native.Keccak
open HashSig (HashInput bigEndianBytes littleEndianBytes)
open HashSig.OverPermutation (sequenceFin keccakHash)

/-! ## The tweakable hash -/

/-- **`th` is the statement's addressed hash** on `PK.seed`'s bytes and the address's. -/
theorem th_eq (seed : PublicParameter) (address : Address) (m : HashInput) :
    th (le18s seed) address.toBytes m =
      le18s (Id.run (Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed address
        m)) := by
  exact (le18_truncateHash (addressedHashInput seed address m)).symm

/-- `th` at the address of the words' numbers. -/
theorem th_adrs (seed : PublicParameter) (m : HashInput) {layer : Nat} {tree : UInt64}
    {t : UInt8} {kp w2 w3 : UInt32} {aty : AddressType} {treeN kpN w2N w3N : Nat}
    (ht : t.toNat = aty.word) (htr : tree.toNat = treeN) (hkp : kp.toNat = kpN)
    (hw2 : w2.toNat = w2N) (hw3 : w3.toNat = w3N) :
    th (le18s seed) (adrs layer tree t kp w2 w3) m =
      le18s (Id.run (Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed
        (makeAddress layer treeN aty kpN w2N w3N) m)) := by
  rw [adrs_eq ht htr hkp hw2 hw3, th_eq]

/-! ## The keys -/

/-- The key of an index on layer `l` is on layer `l`. -/
theorem ofIndex_layer (l : Nat) (idx : UInt64) : (OtsKey.ofIndex l idx).layer = l := rfl

/-- **The key's tree** is the statement's. -/
theorem ofIndex_tree (layer : Layer) {idx : UInt64} {index : Index} (h : idx.toNat = index.val) :
    (OtsKey.ofIndex layer.val idx).tree.toNat = (treeOfIndex layer index).val := by
  obtain ⟨l, hl⟩ := layer
  have : l < 3 := hl
  interval_cases l <;>
    simp [OtsKey.ofIndex, layerHeights, UInt64.toNat_shiftRight, treeOfIndex, bitsBelowLayer,
      layerHeight, Nat.shiftRight_eq_div_pow, h, Nat.div_div_eq_div_mul]

/-- `e & ((1 << h) - 1)` is `e mod 2^h`. -/
theorem toNat_and_mask (e : UInt64) {h : Nat} (hh : h < 64) :
    (e &&& ((1 <<< h.toUInt64) - 1)).toNat = e.toNat % 2 ^ h := by
  have hp : 2 ^ h < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hh
  have h1 : ((1 : UInt64) <<< h.toUInt64).toNat = 2 ^ h := by
    rw [UInt64.toNat_shiftLeft, Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.mod_eq_of_lt hh]
    simp only [UInt64.reduceToNat, Nat.one_mul]
    exact Nat.mod_eq_of_lt hp
  have hle : (1 : UInt64) ≤ 1 <<< h.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, h1]
    exact Nat.one_le_two_pow
  rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _ hle, h1, show (1 : UInt64).toNat = 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- **The key's leaf** is the statement's. -/
theorem ofIndex_leaf (layer : Layer) {idx : UInt64} {index : Index} (h : idx.toNat = index.val) :
    (OtsKey.ofIndex layer.val idx).leaf.toNat = (leafOfIndex layer index).val := by
  obtain ⟨l, hl⟩ := layer
  have hl3 : l < 3 := hl
  have hi : index.val < 2 ^ 26 := index.isLt
  have hh : layerHeights.getD l 0 < 64 := by interval_cases l <;> decide
  simp only [OtsKey.ofIndex]
  rw [UInt64.toNat_toUInt32, toNat_and_mask _ hh, UInt64.toNat_shiftRight, h]
  interval_cases l <;>
    simp [layerHeights, leafOfIndex, bitsBelowLayer, layerHeight, Nat.shiftRight_eq_div_pow] <;>
    omega

/-! ## WOTS+C -/

/-- **`chain` is the statement's chain walk** of the key `(layer, tree, leaf)`. -/
theorem chain_eq (seed : PublicParameter) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    {key : OtsKey} (hl : key.layer = layer.val) (ht : key.tree.toNat = tree.val)
    (hf : key.leaf.toNat = leaf.val) (i : ChainIndex) (start : Nat) :
    ∀ steps, start + steps ≤ 3 → ∀ v : Digest,
      chain (le18s seed) key i.val start steps (le18s v) =
        le18s (Id.run (Verification.chainWalk (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree
          leaf i start steps v))
  | 0, _, _ => rfl
  | steps + 1, hs, v => by
    have ih := chain_eq seed layer tree leaf hl ht hf i start steps (by omega) v
    rw [chain, List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, ← chain, ih]
    unfold Verification.chainWalk
    rw [_root_.Sphincs.walkChain, Id.run_bind, dite_eq_left (by unfold HashSig.chainLength HashSig.winternitzBits; omega)]
    have hi : i.val < 72 := i.isLt
    rw [OtsKey.adrs, hl, th_adrs seed _ (aty := .wotsHash) rfl ht hf
      (by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      (by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])]
    simp only [Nat.one_mul]
    rfl

/-- `codeword` reads only the first 18 bytes. -/
theorem codeword_take (e : List UInt8) : codeword (e.take 18) = codeword e := by
  rw [codeword, codeword, digits_take]

/-- **`encoding`'s first 18 bytes** are the statement's encoding hash. -/
theorem encoding_take (seed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) {key : OtsKey} (hl : key.layer = layer.val)
    (ht : key.tree.toNat = tree.val) (hf : key.leaf.toNat = leaf.val) (msg : Digest) {c : UInt32}
    {c' : EncodingCounter} (hc : c.toNat = c'.toNat) :
    (encoding (le18s seed) key (le18s msg) c).take 18 =
      le18s (Native.SphincsVerifier.encDigest seed layer tree leaf msg c') := by
  have hc' : BitVec.ofNat 32 c.toNat = c' :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hc]; exact Nat.mod_eq_of_lt c'.isLt)
  have h := th_adrs seed (le18s msg ++ bigEndianBytes 4 c') (layer := key.layer) (tree := key.tree)
    (t := 7) (kp := key.leaf) (w2 := 0) (w3 := 0) (aty := .wotsEncoding) (treeN := tree.val)
    (kpN := leaf.val) (w2N := 0) (w3N := 0) rfl ht hf rfl rfl
  rw [hl] at h
  unfold th at h
  rw [encoding, encodeInput, OtsKey.adrs, hl, be32_eq, hc']
  simp only [List.append_assoc] at h ⊢
  exact h

/-- **`wots_leaf`'s leaf is the statement's one-time leaf** of the key `(layer, tree, leaf)`. -/
theorem wotsLeaf_eq (seed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) {key : OtsKey} (hl : key.layer = layer.val)
    (ht : key.tree.toNat = tree.val) (hf : key.leaf.toNat = leaf.val) (msg : Digest) {c : UInt32}
    {c' : EncodingCounter} (hc : c.toNat = c'.toNat) (values : ChainIndex → Digest) :
    (wotsLeaf (le18s seed) key (le18s msg) c
        (List.ofFn fun i ↦ le18s (values i))).map Prod.snd =
      (Id.run (Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree leaf msg
        c' values)).map le18s := by
  rw [Native.SphincsVerifier.otsLeaf_id]
  unfold wotsLeaf encode
  have he := encoding_take seed layer tree leaf hl ht hf msg hc
  generalize hD : Native.SphincsVerifier.encDigest seed layer tree leaf msg c' = D at he
  rw [← codeword_take, he, codeword_eq]
  unfold TargetSum.Valid targetSum
  by_cases hv : HashSig.digitSum (TargetSum.base2bDigits D) = 142
  · rw [ite_eq_left hv, ite_eq_left hv]
    have hends : ((List.range 72).map fun i ↦ chain (le18s seed) key i
        ((digits (le18s D)).getD i 0).toNat (3 - ((digits (le18s D)).getD i 0).toNat)
        ((List.ofFn fun i ↦ le18s (values i)).getD i [])) =
        List.ofFn fun i : ChainIndex ↦ le18s (Id.run (Verification.chainWalk (m := Id)
          LeanVM.Semantics.keccakF1600 seed layer tree leaf i (TargetSum.base2bDigits D i).val
          (3 - (TargetSum.base2bDigits D i).val) (values i))) := by
      apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]; rfl)
      intro i h1 h2
      have hi : i < 72 := by simpa using h1
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      have hv : (List.ofFn fun i ↦ le18s (values i)).getD i [] = le18s (values ⟨i, hi⟩) := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi), Option.getD_some,
          List.getElem_ofFn]
      have hd3 : (TargetSum.base2bDigits D ⟨i, hi⟩).val ≤ 3 :=
        Nat.le_of_lt_succ (TargetSum.base2bDigits D ⟨i, hi⟩).isLt
      rw [hv, getD_digits D hi]
      exact chain_eq seed layer tree leaf hl ht hf ⟨i, hi⟩ _ _ (by omega) _
    simp only [Option.map_some]
    rw [hends, wotsLeafHash, OtsKey.adrs,
      hl, th_adrs seed _ (aty := .wotsPublicKey) rfl ht hf rfl rfl, flatten_ofFn_s]
    rfl
  · rw [ite_eq_right hv, ite_eq_right hv]
    rfl

/-! ## Merkle paths -/

/-- The node's side: bit `j` of the index. -/
theorem and_one_iff {e j : Nat} : e >>> j &&& 1 = 0 ↔ e.testBit j = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod,
    decide_eq_false_iff_not]
  omega

/-- **`path_fold` is `foldPath`** when each node is the statement's on the children's bytes. -/
theorem pathFold_eq {n : Nat} (nodeB : Nat → Nat → List UInt8 → List UInt8)
    (nodeS : Nat → Nat → HashInput → Id Digest) (e : Nat) (path : Fin n → Digest) (leaf : Digest)
    (hnode : ∀ l < n, ∀ a b : Digest, nodeB (l + 1) (e >>> (l + 1)) (le18s a ++ le18s b) =
      le18s (Id.run (nodeS l (e / 2 ^ (l + 1)) (nodePayload a b)))) :
    pathFold (le18s leaf) e (List.ofFn fun j ↦ le18s (path j)) nodeB =
      le18s (Id.run (foldPath nodeS e (fun l ↦ if h : l < n then path ⟨l, h⟩ else 0) n leaf)) := by
  suffices key : ∀ j, j ≤ n →
      (List.range j).foldl (fun current z ↦
        nodeB (z + 1) (e >>> (z + 1))
          (if e >>> z &&& 1 = 0
            then current ++ (List.ofFn fun j ↦ le18s (path j)).getD z []
            else (List.ofFn fun j ↦ le18s (path j)).getD z [] ++ current)) (le18s leaf) =
      le18s (Id.run (foldPath nodeS e (fun l ↦ if h : l < n then path ⟨l, h⟩ else 0) j leaf)) by
    rw [pathFold, List.length_ofFn]
    exact key n le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
      foldPath, Id.run_bind]
    have hjn : j < n := by omega
    have hsib : (List.ofFn fun j ↦ le18s (path j)).getD j [] = le18s (path ⟨j, hjn⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hjn),
        Option.getD_some, List.getElem_ofFn]
    rw [hsib, dite_eq_left hjn]
    cases hb : e.testBit j
    · rw [ite_eq_left (and_one_iff.mpr hb), ite_eq_right Bool.false_ne_true]
      exact hnode j hjn _ _
    · rw [ite_eq_right (fun h ↦ absurd (and_one_iff.mp h) (by rw [hb]; decide)),
        ite_eq_left (rfl : true = true)]
      exact hnode j hjn _ _

/-- **`tree_fold` is the statement's fold up the key's tree**, its path of `n ≤ 10` nodes. -/
theorem treeFold_eq (seed : PublicParameter) (layer : Layer) (tree : TreeIndex)
    (leaf : TreeLeafIndex) {key : OtsKey} (hl : key.layer = layer.val)
    (ht : key.tree.toNat = tree.val) (hf : key.leaf.toNat = leaf.val) {n : Nat} (hn : n ≤ 10)
    (path : Fin n → Digest) (v : Digest) :
    treeFold (le18s seed) key (le18s v) (List.ofFn fun j ↦ le18s (path j)) =
      le18s (Id.run (Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree
        leaf (fun l ↦ if h : l < n then path ⟨l, h⟩ else 0) n v)) := by
  rw [treeFold, hf]
  refine pathFold_eq _ _ _ _ _ fun l hl' a b ↦ ?_
  have hlf : leaf.val < 1024 := leaf.isLt
  rw [node, hl, th_adrs seed _ (aty := .tree) rfl ht rfl
      (by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      (by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))])]
  rfl

/-! ## FORS -/

/-- **`fors_recover` is the statement's FORS key** of the opening at the leaves. -/
theorem forsRecover_eq (seed : PublicParameter) {idx : UInt64} {index : Index}
    (h : idx.toNat = index.val) (leaves : ForsTreeIndex → ForsLeafIndex)
    (op : ForsTreeIndex → _root_.Sphincs.ForsTreeOpening) :
    forsRecover (le18s seed) idx (List.ofFn fun c ↦ (leaves c).val)
        (List.ofFn fun c ↦ ⟨le18s (op c).secret, List.ofFn fun z ↦ le18s ((op c).path z)⟩) =
      le18s (Id.run (Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600 seed index
        leaves op)) := by
  have ht0 : (OtsKey.ofIndex 0 idx).tree.toNat = (treeOfIndex 0 index).val := ofIndex_tree 0 h
  have hf0 : (OtsKey.ofIndex 0 idx).leaf.toNat = (leafOfIndex 0 index).val := ofIndex_leaf 0 h
  have hroots : ((List.range 28).map fun c ↦
      pathFold (forsLeaf (le18s seed) idx c
        ((List.ofFn fun c ↦ (leaves c).val).getD c 0)
        ((List.ofFn fun c ↦ (⟨le18s (op c).secret, List.ofFn fun z ↦ le18s ((op c).path z)⟩ :
          ForsTreeOpening)).getD c ⟨[], []⟩).secret)
        ((List.ofFn fun c ↦ (leaves c).val).getD c 0)
        ((List.ofFn fun c ↦ (⟨le18s (op c).secret, List.ofFn fun z ↦ le18s ((op c).path z)⟩ :
          ForsTreeOpening)).getD c ⟨[], []⟩).path
        fun z j pair ↦ forsNode (le18s seed) idx c z j pair) =
      List.ofFn fun c : ForsTreeIndex ↦ le18s (Id.run (Verification.forsTreeRecover (m := Id)
        LeanVM.Semantics.keccakF1600 seed index c (leaves c) (op c))) := by
    apply List.ext_getElem (by rw [List.length_map, List.length_range, List.length_ofFn]; rfl)
    intro c h1 h2
    have hc : c < 28 := by simpa using h1
    have hl : (List.ofFn fun c ↦ (leaves c).val).getD c 0 = (leaves ⟨c, hc⟩).val := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hc), Option.getD_some,
        List.getElem_ofFn]
    have ho : (List.ofFn fun c ↦ (⟨le18s (op c).secret, List.ofFn fun z ↦ le18s ((op c).path z)⟩ :
        ForsTreeOpening)).getD c ⟨[], []⟩ =
        ⟨le18s (op ⟨c, hc⟩).secret, List.ofFn fun z ↦ le18s ((op ⟨c, hc⟩).path z)⟩ := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hc), Option.getD_some,
        List.getElem_ofFn]
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn, hl, ho]
    have hs := (leaves ⟨c, hc⟩).isLt
    unfold forsTreeHeight at hs
    have hleaf : forsLeaf (le18s seed) idx c (leaves ⟨c, hc⟩).val
        (le18s (op ⟨c, hc⟩).secret) = le18s (Id.run (Verification.forsLeafHash (m := Id)
          LeanVM.Semantics.keccakF1600 seed index ⟨c, hc⟩ (leaves ⟨c, hc⟩) (op ⟨c, hc⟩).secret)) := by
      rw [forsLeaf, forsNodeAdrs, forsKeyOf, OtsKey.adrs,
        ofIndex_layer, th_adrs seed _ (aty := .forsTree) rfl ht0 hf0 rfl
        (by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by
          rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq])]
      rfl
    rw [hleaf]
    unfold Verification.forsTreeRecover
    rw [Id.run_bind]
    refine pathFold_eq _ _ _ _ _ fun l hl' a b ↦ ?_
    unfold forsTreeHeight at hl'
    rw [forsNode, forsNodeAdrs, forsKeyOf, OtsKey.adrs, ofIndex_layer,
      th_adrs seed _ (aty := .forsTree) rfl ht0 hf0
      (by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
      (by rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by
          rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
          have : (leaves ⟨c, hc⟩).val / 2 ^ (l + 1) < 2 ^ 10 :=
            lt_of_le_of_lt (Nat.div_le_self _ _) hs
          have : 2 ^ (10 - (l + 1)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
          nlinarith), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow])]
    rfl
  rw [forsRecover, hroots, forsKey, forsKeyOf, OtsKey.adrs, ofIndex_layer,
    th_adrs seed _ (aty := .forsRoots) rfl ht0 hf0 rfl rfl, flatten_ofFn_s,
    Verification.forsRecover, Id.run_bind, Native.SphincsVerifier.sequenceFin_id]
  rfl

end NativeRustc.Sphincs
