module

public import NativeRustc.Sphincs.Digest
public import NativeRustc.Sphincs.ParseBytes
public import NativeRustc.Sphincs.SigMem

/-!
# The Rust functions are the statement's

Each function of `NativeRustc.Sphincs.Model` is the statement's function of `HashSig` or `Sphincs`,
on the key the statement's `(layer, tree, leaf)` names (`IsKey`): the key of an index
(`isKey_ofIndex`), a chain (`chain_eq`), the one-time leaf (`wotsLeaf_eq`), a climb up a path
(`climb_eq`, `treeFold_eq`) and FORS (`forsRecover_eq`).
-/

@[expose] public section

namespace NativeRustc.Sphincs

open NativeRustc.Keccak Native.Keccak

/-- The key `key` is the statement's `(layer, tree, leaf)`. -/
def IsKey (key : OtsKey) (layer tree leaf : Nat) : Prop :=
  key.layer = layer ∧ key.tree.toNat = tree ∧ key.leaf.toNat = leaf

/-- **A key's address** is the statement's. -/
theorem key_adrs {key : OtsKey} {layer tree leaf : Nat} (hk : IsKey key layer tree leaf)
    (type word2 word3 : Nat) :
    _root_.HashSig.address layer tree type leaf word2 word3 =
      key.adrs type.toUInt8 word2.toUInt32 word3.toUInt32 := by
  obtain ⟨hl, ht, hf⟩ := hk
  rw [address_eq, OtsKey.adrs, hl, ← ht, ← hf]
  simp

/-- **The key of an index** is the statement's `position`. -/
theorem isKey_ofIndex {l : Nat} (hl : l < 3) {idx : UInt64} {index : Nat} (h : idx.toNat = index) :
    IsKey (OtsKey.ofIndex l idx) l (_root_.Sphincs.position index l).1
      (_root_.Sphincs.position index l).2 := by
  have hh : layerHeights.getD l 0 < 64 := by interval_cases l <;> decide
  refine ⟨rfl, ?_, ?_⟩
  · interval_cases l <;>
      simp [OtsKey.ofIndex, layerHeights, _root_.Sphincs.position, _root_.Sphincs.layerHeights,
        UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, h, Nat.div_div_eq_div_mul]
  · simp only [OtsKey.ofIndex]
    rw [UInt64.toNat_toUInt32, toNat_and_mask _ hh, UInt64.toNat_shiftRight, h]
    interval_cases l <;>
      simp [layerHeights, _root_.Sphincs.position, _root_.Sphincs.layerHeights,
        Nat.shiftRight_eq_div_pow] <;> omega

/-! ## WOTS+C -/

/-- **`chain` is the statement's chain** of the key. -/
theorem chain_eq (P : List UInt8) {key : OtsKey} {layer tree leaf : Nat}
    (hk : IsKey key layer tree leaf) (i start stop : Nat) (v : List UInt8) :
    _root_.HashSig.chain P layer tree leaf i v start stop = chain P key i start (stop - start) v := by
  rw [_root_.HashSig.chain, chain]
  refine List.foldl_ext _ _ _ fun cur j _ ↦ ?_
  rw [th_eq, key_adrs hk]
  rfl

theorem run_digits (P : List UInt8) (layer tree leaf : Nat) (M counter : List UInt8) :
    Id.run (_root_.Sphincs.digits (m := Id) LeanVM.Semantics.keccakF1600 P layer tree leaf M counter) =
      (List.range 40).map fun i ↦ _root_.Sphincs.toNat (hashBytes (P ++
        _root_.HashSig.address layer tree _root_.Sphincs.AddressType.encoding leaf ++ M ++ counter)) /
        2 ^ (256 - 4 * (i + 1)) % 16 :=
  rfl

/-- **`wots_leaf`'s leaf is the statement's one-time leaf** of the key, from a signature `sig` of
the counter and the 40 chain values. -/
theorem wotsLeaf_eq (P : List UInt8) {key : OtsKey} {layer tree leaf : Nat}
    (hk : IsKey key layer tree leaf) (M sig : List UInt8) (hsig : sig.length = 804) :
    Id.run (_root_.Sphincs.wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P
      layer tree leaf M sig) =
      (wotsLeaf P key M (be32Of (sig.take 4))
        ((List.range 40).map fun i ↦ slice sig (4 + 20 * i) 20)).map Prod.snd := by
  have hc : be32 (be32Of (sig.take 4)) = sig.take 4 :=
    be32_be32Of _ (by simp; omega)
  have hh : encoding P key M (be32Of (sig.take 4)) =
      _root_.HashSig.keccak (P ++ _root_.HashSig.address layer tree 7 leaf ++ M ++ sig.take 4) := by
    rw [encoding, encodeInput, hc, key_adrs hk]
    rfl
  have hlen : (encoding P key M (be32Of (sig.take 4))).length = 32 := length_hashBytes _
  have hx : _root_.Sphincs.digits P layer tree leaf M (sig.take 4) =
      (digits (encoding P key M (be32Of (sig.take 4)))).map UInt8.toNat := by
    rw [_root_.Sphincs.digits, ← hh]
    exact digits_eq_hash _ hlen
  rw [hx]
  unfold wotsLeaf encode
  rw [codeword_eq _ hlen, digits_eq_hash _ hlen]
  generalize digits (encoding P key M (be32Of (List.take 4 sig))) = D
  by_cases hs : (D.map UInt8.toNat).sum = _root_.Sphincs.targetSum
  · have hlen36 : (_root_.Sphincs.chunks (List.drop 4 sig) _root_.Sphincs.valueBytes).length = 40 := by
      simp [_root_.Sphincs.chunks, _root_.Sphincs.valueBytes]; omega
    have hends : ((_root_.Sphincs.chunks (List.drop 4 sig) _root_.Sphincs.valueBytes).zipIdx.map
        fun x ↦ Id.run (_root_.Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 P layer tree
          leaf x.2 x.1 ((D.map UInt8.toNat).getD x.2 0) (_root_.Sphincs.chainLength - 1))) =
        (List.range 40).map fun i ↦ chain P key i (D.getD i 0).toNat (15 - (D.getD i 0).toNat)
          (((List.range 40).map fun i ↦ slice sig (4 + 20 * i) 20).getD i []) := by
      apply List.ext_getElem (by simp [hlen36])
      intro i h1 h2
      have hi : i < 40 := by simpa using h2
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, chain_eq P hk, hget]
      have hch : (_root_.Sphincs.chunks (List.drop 4 sig) _root_.Sphincs.valueBytes)[i]'(by omega) =
          slice sig (4 + 20 * i) 20 := by
        simp only [_root_.Sphincs.chunks, _root_.Sphincs.valueBytes, List.getElem_map,
          List.getElem_range, slice, List.drop_drop, Nat.add_comm 4]
      have hgd : ((List.range 40).map fun i ↦ slice sig (4 + 20 * i) 20).getD i [] =
          slice sig (4 + 20 * i) 20 := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hgd]
      simp only [slice, List.drop_drop, _root_.HashSig.valueBytes, Nat.add_comm 4]
      rfl
    simp only [hs, ne_eq, not_true, ite_false, ite_true, Option.map_some]
    rw [_root_.HashSig.wotsLeaf, hends, wotsLeafHash, th_eq, key_adrs hk]
    rfl
  · rw [ite_eq_right hs]
    simp only [ne_eq, hs, not_false_eq_true, ite_true, Option.map_none]

/-! ## Paths and FORS -/

/-- A slice of a slice. -/
theorem slice_slice (sb : List UInt8) (a len b m : Nat) (h : b + m ≤ len) :
    slice (slice sb a len) b m = slice sb (a + b) m := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

theorem drop_slice (sb : List UInt8) (a len k : Nat) :
    (slice sb a len).drop k = slice sb (a + k) (len - k) := by
  simp only [slice, List.drop_take, List.drop_drop]

theorem take_slice (sb : List UInt8) (a len k : Nat) :
    (slice sb a len).take k = slice sb a (min k len) := by
  simp only [slice, List.take_take]

/-- **`climb` is `path_fold`** when each node is. -/
theorem climb_eq (node nodeM : Nat → Nat → List UInt8 → List UInt8)
    (hn : ∀ z j x, node z j x = nodeM z j x) (value : List UInt8) (e : Nat)
    (path : List (List UInt8)) :
    _root_.HashSig.climb node value e path = pathFold value e path nodeM := by
  have hz : path.zipIdx = (List.range path.length).map fun z ↦ (path.getD z [], z) := by
    apply List.ext_getElem (by simp)
    intro z h1 h2
    have hz' : z < path.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, hz']
  rw [_root_.HashSig.climb, hz, List.foldl_map, pathFold]
  refine List.foldl_ext _ _ _ fun cur z _ ↦ ?_
  simp only [hn, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

/-- **The tree's node** is the statement's. -/
theorem treeNode_eq (P : List UInt8) {key : OtsKey} {layer tree leaf : Nat}
    (hk : IsKey key layer tree leaf) (z j : Nat) (x : List UInt8) :
    _root_.HashSig.treeNode P layer tree z j x = node P key z j x := by
  obtain ⟨hl, ht, -⟩ := hk
  rw [_root_.HashSig.treeNode, th_eq, address_eq, node, hl, ← ht]
  simp

/-- **`tree_fold` is the statement's climb** up the key's tree. -/
theorem treeFold_eq (P : List UInt8) {key : OtsKey} {layer tree leaf : Nat}
    (hk : IsKey key layer tree leaf) (v : List UInt8) (path : List (List UInt8)) :
    _root_.HashSig.climb (_root_.HashSig.treeNode P layer tree) v leaf path = treeFold P key v path := by
  rw [climb_eq _ (fun z j x ↦ node P key z j x) (treeNode_eq P hk), treeFold, hk.2.2]

/-- **A FORS node** is the statement's, under the bottom key. -/
theorem forsNode_eq (P : List UInt8) {idx : UInt64} {tree leaf : Nat}
    (hk : IsKey (OtsKey.ofIndex 0 idx) 0 tree leaf) (c z i : Nat) (x : List UInt8) :
    _root_.Sphincs.forsNode P tree leaf c z i x = forsNode P idx c z i x := by
  rw [_root_.Sphincs.forsNode, th_eq, key_adrs hk]
  simp only [forsNode, forsNodeAdrs, forsKeyOf, Nat.shiftLeft_eq]
  rfl

/-- **`fors_recover` is the statement's FORS key** at the leaf indices, from the signature
`sb`'s FORS openings. -/
theorem forsRecover_eq (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    (indices : List Nat) (hind : indices.length = 17) (sb : List UInt8) (hsb : sb.length = 6772) :
    Id.run (_root_.Sphincs.forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P
      (_root_.Sphincs.position index 0).1 (_root_.Sphincs.position index 0).2 indices
      ((sb.drop 20).take 3740)) = forsRecover P idx indices (Signature.fromBytes sb).fors := by
  have hk := isKey_ofIndex (l := 0) (by omega) h
  have hsig : ((sb.drop 20).take 3740).length = 220 * 17 := by simp; omega
  unfold _root_.Sphincs.forsPublicKeyFromSignature
  simp only [Id.run_bind, mapM_id]
  have hs198 : (_root_.Sphincs.forsTreeHeight + 1) * _root_.Sphincs.valueBytes = 220 := rfl
  have hvb : _root_.Sphincs.valueBytes = 20 := rfl
  rw [forsRecover, forsKey, run_tweakableHash, key_adrs hk _ _ _, hs198, chunks_eq _ (by omega) hsig, hvb]
  refine congrArg (fun L ↦ th P (OtsKey.adrs (OtsKey.ofIndex 0 idx) (4 : Nat).toUInt8 (0 : Nat).toUInt32
    (0 : Nat).toUInt32) (List.flatten L)) ?_
  apply List.ext_getElem (by simp [hind, chunks_eq_slices])
  intro c h1 h2
  have hc : c < 17 := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, List.getElem_range]
  have hop : slice (List.take 3740 (List.drop 20 sb)) (220 * c) 220 = slice sb (20 + 220 * c) 220 :=
    slice_slice sb 20 3740 (220 * c) 220 (by omega)
  have hget : (Signature.fromBytes sb).fors.getD c ⟨[], []⟩ =
      ⟨slice sb (20 + 220 * c) 20, (List.range 10).map fun z ↦ slice sb (40 + 220 * c + 20 * z) 20⟩ := by
    simp [Signature.fromBytes, List.getD_eq_getElem?_getD, hc]
  have hdrop : _root_.Sphincs.chunks (List.drop 20 (slice sb (20 + 220 * c) 220)) 20 =
      (List.range 10).map fun z ↦ slice sb (40 + 220 * c + 20 * z) 20 := by
    rw [chunks_eq _ (n := 10) (by omega) (by rw [List.length_drop, length_slice (by omega)])]
    refine List.map_congr_left fun z hz ↦ ?_
    rw [List.mem_range] at hz
    rw [drop_slice, slice_slice _ _ _ _ _ (by omega)]
    congr 1
    omega
  have hgetD : indices.getD c 0 = indices[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [Nat.zero_add, hop, take_slice, hpath, hget, hgetD, forsNode_eq P hk c 0 indices[c],
    climb_eq _ (fun z j x ↦ forsNode P idx c z j x) (fun z j x ↦ forsNode_eq P hk c z j x)]
  rfl

end NativeRustc.Sphincs
