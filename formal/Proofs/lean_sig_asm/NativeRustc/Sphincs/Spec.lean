module

public import NativeRustc.Sphincs.Digest
public import NativeRustc.Sphincs.ParseBytes
public import NativeRustc.Sphincs.SigMem

/-!
# The Rust functions are the statement's

Each function of `NativeRustc.Sphincs.Model` is the statement's function of `Sphincs` over
Keccak-f[1600] in `Id`, on the key the statement's `(layer, tree, leaf)` names (`IsKey`): the key
of an index (`isKey_ofIndex`), a chain (`chain_eq`), the one-time leaf (`wotsLeaf_eq`), a climb up
a path (`climb_eq`, `treeFold_eq`) and FORS (`forsRecover_eq`).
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
    Id.run (_root_.Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 P layer tree leaf i v start
      stop) = chain P key i start (stop - start) v := by
  rw [_root_.Sphincs.chain, foldlM_id, chain]
  refine List.foldl_ext _ _ _ fun cur j _ ↦ ?_
  rw [run_tweakableHash, key_adrs hk]
  rfl

theorem run_digits (P : List UInt8) (layer tree leaf : Nat) (M counter : List UInt8) :
    Id.run (_root_.Sphincs.digits (m := Id) LeanVM.Semantics.keccakF1600 P layer tree leaf M counter) =
      (List.range 36).map fun i ↦ _root_.HashSig.ofBigEndian (hashBytes (P ++
        _root_.HashSig.address layer tree _root_.Sphincs.AddressType.encoding leaf ++ M ++ counter)) /
        2 ^ (256 - 4 * (i + 1)) % 16 :=
  rfl

/-- **`wots_leaf`'s leaf is the statement's one-time leaf** of the key, from a signature `sig` of
the counter and the 36 chain values. -/
theorem wotsLeaf_eq (P : List UInt8) {key : OtsKey} {layer tree leaf : Nat}
    (hk : IsKey key layer tree leaf) (M sig : List UInt8) (hsig : sig.length = 652) :
    Id.run (_root_.Sphincs.wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P
      layer tree leaf M sig) =
      (wotsLeaf P key M (be32Of (sig.take 4))
        ((List.range 36).map fun i ↦ slice sig (4 + 18 * i) 18)).map Prod.snd := by
  have hc : be32 (be32Of (sig.take 4)) = sig.take 4 :=
    be32_be32Of _ (by simp; omega)
  have hh : encoding P key M (be32Of (sig.take 4)) =
      hashBytes (P ++ _root_.HashSig.address layer tree _root_.Sphincs.AddressType.encoding leaf ++
        M ++ sig.take 4) := by
    rw [encoding, encodeInput, hc, key_adrs hk]
    rfl
  have hlen : (encoding P key M (be32Of (sig.take 4))).length = 32 := length_hashBytes _
  have hx := digits_eq_hash _ hlen
  unfold _root_.Sphincs.wotsPublicKeyFromSignature
  simp only [Id.run_bind, run_digits, ← hh, hx]
  unfold wotsLeaf encode
  rw [codeword_eq _ hlen, hx]
  generalize digits (encoding P key M (be32Of (List.take 4 sig))) = D
  have hget : ∀ i, (D.map UInt8.toNat).getD i 0 = (D.getD i 0).toNat := fun i ↦ by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases D[i]? <;> rfl
  by_cases hs : (D.map UInt8.toNat).sum = _root_.Sphincs.targetSum
  · have hlen36 : (_root_.Sphincs.chunks (List.drop 4 sig) _root_.Sphincs.valueBytes).length = 36 := by
      simp [_root_.Sphincs.chunks, _root_.Sphincs.valueBytes]; omega
    have hends : ((_root_.Sphincs.chunks (List.drop 4 sig) _root_.Sphincs.valueBytes).zipIdx.map
        fun x ↦ Id.run (_root_.Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 P layer tree
          leaf x.2 x.1 ((D.map UInt8.toNat).getD x.2 0) (_root_.Sphincs.chainLength - 1))) =
        (List.range 36).map fun i ↦ chain P key i (D.getD i 0).toNat (15 - (D.getD i 0).toNat)
          (((List.range 36).map fun i ↦ slice sig (4 + 18 * i) 18).getD i []) := by
      apply List.ext_getElem (by simp [hlen36])
      intro i h1 h2
      have hi : i < 36 := by simpa using h2
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, chain_eq P hk, hget]
      have hch : (_root_.Sphincs.chunks (List.drop 4 sig) _root_.Sphincs.valueBytes)[i]'(by omega) =
          slice sig (4 + 18 * i) 18 := by
        simp only [_root_.Sphincs.chunks, _root_.Sphincs.valueBytes, List.getElem_map,
          List.getElem_range, slice, List.drop_drop, Nat.add_comm 4]
      have hgd : ((List.range 36).map fun i ↦ slice sig (4 + 18 * i) 18).getD i [] =
          slice sig (4 + 18 * i) 18 := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hgd]
      simp only [Nat.zero_add]
      rw [hch]
      rfl
    simp only [hs, ne_eq, not_true, ite_false, ite_true, Option.map_some, Id.run_bind, mapM_id,
      hends]
    rw [Id.run_map, run_tweakableHash, key_adrs hk]
    rfl
  · rw [ite_eq_left hs, ite_eq_right hs]
    rfl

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

/-- The statement's chunks of `size n` bytes are `n` slices. -/
theorem chunks_eq (x : List UInt8) {size n : Nat} (hs : 0 < size) (hx : x.length = size * n) :
    _root_.Sphincs.chunks x size = (List.range n).map fun i ↦ slice x (size * i) size := by
  simp only [_root_.Sphincs.chunks, hx, slice]
  rw [show (size * n + size - 1) / size = n by
    rw [show size * n + size - 1 = size * n + (size - 1) by omega, Nat.mul_add_div hs,
      Nat.div_eq_of_lt (by omega), Nat.add_zero]]

/-- **`climb` is `path_fold`** when each node is. -/
theorem climb_eq (node : Nat → Nat → List UInt8 → Id (List UInt8))
    (nodeM : Nat → Nat → List UInt8 → List UInt8)
    (hn : ∀ z j x, Id.run (node z j x) = nodeM z j x) (value : List UInt8) (e : Nat)
    (path : List (List UInt8)) :
    Id.run (_root_.Sphincs.climb node value e path) = pathFold value e path nodeM := by
  have hz : path.zipIdx = (List.range path.length).map fun z ↦ (path.getD z [], z) := by
    apply List.ext_getElem (by simp)
    intro z h1 h2
    have hz' : z < path.length := by simpa using h1
    simp [List.getD_eq_getElem?_getD, hz']
  rw [_root_.Sphincs.climb, foldlM_id, hz, List.foldl_map, pathFold]
  refine List.foldl_ext _ _ _ fun cur z _ ↦ ?_
  simp only [hn, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

/-- **The tree's node** is the statement's. -/
theorem treeNode_eq (P : List UInt8) {key : OtsKey} {layer tree leaf : Nat}
    (hk : IsKey key layer tree leaf) (z j : Nat) (x : List UInt8) :
    Id.run (_root_.Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 P layer tree z j x) =
      node P key z j x := by
  obtain ⟨hl, ht, -⟩ := hk
  rw [_root_.Sphincs.treeNode, run_tweakableHash, address_eq, node, hl, ← ht]
  simp
  rfl

/-- **`tree_fold` is the statement's climb** up the key's tree. -/
theorem treeFold_eq (P : List UInt8) {key : OtsKey} {layer tree leaf : Nat}
    (hk : IsKey key layer tree leaf) (v : List UInt8) (path : List (List UInt8)) :
    Id.run (_root_.Sphincs.climb (_root_.Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 P
      layer tree) v leaf path) = treeFold P key v path := by
  rw [climb_eq _ (fun z j x ↦ node P key z j x) (treeNode_eq P hk) , treeFold, hk.2.2]

/-- **A FORS node** is the statement's. -/
theorem forsNode_eq (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    (c z i : Nat) (x : List UInt8) :
    Id.run (_root_.Sphincs.forsNode (m := Id) LeanVM.Semantics.keccakF1600 P
      (_root_.Sphincs.position index 0).1 (_root_.Sphincs.position index 0).2 c z i x) =
      forsNode P idx c z i x := by
  rw [_root_.Sphincs.forsNode, run_tweakableHash, key_adrs (isKey_ofIndex (l := 0) (by omega) h)]
  simp only [forsNode, forsNodeAdrs, forsKeyOf, Nat.shiftLeft_eq]
  rfl

/-- **`fors_recover` is the statement's FORS key** at the leaf indices, from the signature
`sb`'s FORS openings. -/
theorem forsRecover_eq (P : List UInt8) {idx : UInt64} {index : Nat} (h : idx.toNat = index)
    (indices : List Nat) (hind : indices.length = 16) (sb : List UInt8) (hsb : sb.length = 5646) :
    Id.run (_root_.Sphincs.forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 P
      (_root_.Sphincs.position index 0).1 (_root_.Sphincs.position index 0).2 indices
      ((sb.drop 18).take 3168)) = forsRecover P idx indices (Signature.fromBytes sb).fors := by
  have hk := isKey_ofIndex (l := 0) (by omega) h
  have hsig : ((sb.drop 18).take 3168).length = 198 * 16 := by simp; omega
  unfold _root_.Sphincs.forsPublicKeyFromSignature
  simp only [Id.run_bind, mapM_id]
  have hs198 : (_root_.Sphincs.forsTreeHeight + 1) * _root_.Sphincs.valueBytes = 198 := rfl
  have hvb : _root_.Sphincs.valueBytes = 18 := rfl
  rw [forsRecover, forsKey, run_tweakableHash, key_adrs hk _ _ _, hs198, chunks_eq _ (by omega) hsig, hvb]
  refine congrArg (fun L ↦ th P (OtsKey.adrs (OtsKey.ofIndex 0 idx) (4 : Nat).toUInt8 (0 : Nat).toUInt32
    (0 : Nat).toUInt32) (List.flatten L)) ?_
  apply List.ext_getElem (by simp [hind])
  intro c h1 h2
  have hc : c < 16 := by simpa using h2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, List.getElem_range]
  have hop : slice (List.take 3168 (List.drop 18 sb)) (198 * c) 198 = slice sb (18 + 198 * c) 198 :=
    slice_slice sb 18 3168 (198 * c) 198 (by omega)
  have hget : (Signature.fromBytes sb).fors.getD c ⟨[], []⟩ =
      ⟨slice sb (18 + 198 * c) 18, (List.range 10).map fun z ↦ slice sb (36 + 198 * c + 18 * z) 18⟩ := by
    simp [Signature.fromBytes, List.getD_eq_getElem?_getD, hc]
  have hdrop : _root_.Sphincs.chunks (List.drop 18 (slice sb (18 + 198 * c) 198)) 18 =
      (List.range 10).map fun z ↦ slice sb (36 + 198 * c + 18 * z) 18 := by
    rw [chunks_eq _ (n := 10) (by omega) (by rw [List.length_drop, length_slice (by omega)])]
    refine List.map_congr_left fun z hz ↦ ?_
    rw [List.mem_range] at hz
    rw [drop_slice, slice_slice _ _ _ _ _ (by omega)]
    congr 1
    omega
  have hgetD : indices.getD c 0 = indices[c] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [Nat.zero_add, hop, take_slice, hdrop, hget, hgetD, forsNode_eq P h c 0 indices[c],
    climb_eq _ (fun z j x ↦ forsNode P idx c z j x) (fun z j x ↦ forsNode_eq P h c z j x)]
  rfl

end NativeRustc.Sphincs
