module

public import NativeRustc.Xmss.Codeword
public import NativeRustc.Sphincs.Spec

/-!
# The Rust functions are the statement's

Each function of `NativeRustc.Xmss.Model` is the statement's function of `HashSig` or `LeanXmss`
at layer `0` and tree `0`: the address (`address_eq`, by `bigEndian_four`), `th` (`th_eq`), a
chain (`chain_eq`), the message digest's input (`digestInput_eq`), the one-time leaf
(`wotsLeaf_eq`, nothing exactly when the statement's digits are no codeword) and a node (`node_eq`).
-/

@[expose] public section

namespace NativeRustc.Xmss

open NativeRustc.Keccak Native.Keccak

/-- **`u32::to_be_bytes`** of a number cut to 32 bits. -/
theorem bigEndian_four (x : Nat) : _root_.HashSig.bigEndian 4 x = be32 x.toUInt32 := by
  simp only [_root_.HashSig.bigEndian, be32, u32Bytes, leBytes,
    show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp [Nat.toUInt32, Nat.toUInt8] <;> omega

/-- **The statement's address** at layer and tree `0` is `adrs` of the numbers cut to the words'
widths. -/
theorem address_eq (type keyPair word2 word3 : Nat) :
    _root_.HashSig.address 0 0 type keyPair word2 word3 =
      adrs type.toUInt8 keyPair.toUInt32 word2.toUInt32 word3.toUInt32 := by
  have h1 : _root_.HashSig.bigEndian 1 type = [type.toUInt8] := by simp [_root_.HashSig.bigEndian]
  have h8 : _root_.HashSig.bigEndian 8 0 = List.replicate 8 0 := rfl
  simp only [_root_.HashSig.address, adrs, bigEndian_four, h1, h8]
  rfl

/-- **`th` is the statement's tweakable hash.** -/
theorem th_eq (P a x : List UInt8) : _root_.HashSig.th P a x = th P a x :=
  rfl

/-- **`chain` is the statement's chain** of key `e`. -/
theorem chain_eq (P : List UInt8) (e i start stop : Nat) (v : List UInt8) :
    _root_.HashSig.chain P 0 0 e i v start stop = chain P e.toUInt32 i start (stop - start) v := by
  rw [_root_.HashSig.chain, chain]
  refine List.foldl_ext _ _ _ fun cur j _ ↦ ?_
  rw [th_eq, address_eq]
  rfl

/-- The statement's digest input is `digest_input`'s. -/
theorem digestInput_eq (R P root : List UInt8) (msg : _root_.HashSig.Message) (e : Nat) :
    _root_.LeanXmss.digestInput R P root msg e =
      digestInput R P root e.toUInt32 msg.bytes.toList := by
  rw [_root_.LeanXmss.digestInput, digestInput, bigEndian_four]
  rfl

/-- **`wots_leaf`'s leaf is the statement's one-time leaf** of key `e`, and nothing exactly when the
statement's digits are no codeword. -/
theorem wotsLeaf_eq (P root R : List UInt8) (e : Nat) (msg : _root_.HashSig.Message)
    (values : List (List UInt8)) (hv : values.length = 80) :
    wotsLeaf P root e.toUInt32 msg.bytes.toList R values =
      let x := _root_.HashSig.base2b (_root_.HashSig.keccak (_root_.LeanXmss.digestInput R P root msg e))
        2 _root_.LeanXmss.chainCount
      if x.sum ≠ _root_.LeanXmss.targetSum then none
      else some (_root_.HashSig.wotsLeaf P 0 0 e _root_.LeanXmss.chainLength x values) := by
  have hlen : (messageDigest R P root e.toUInt32 msg.bytes.toList).length = 32 :=
    length_hashBytes _
  have hh : messageDigest R P root e.toUInt32 msg.bytes.toList =
      _root_.HashSig.keccak (_root_.LeanXmss.digestInput R P root msg e) := by
    rw [digestInput_eq]
    rfl
  rw [← hh]
  unfold wotsLeaf
  rw [codeword_eq _ hlen, digits_eq_hash _ hlen]
  generalize digits (messageDigest R P root e.toUInt32 msg.bytes.toList) = D
  by_cases hs : (D.map UInt8.toNat).sum = _root_.LeanXmss.targetSum
  · have hget : ∀ i, (D.map UInt8.toNat).getD i 0 = (D.getD i 0).toNat := fun i ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases D[i]? <;> rfl
    have hends : (values.zipIdx.map fun (value, i) ↦ _root_.HashSig.chain P 0 0 e i value
          ((D.map UInt8.toNat).getD i 0) (_root_.LeanXmss.chainLength - 1)) =
        chainEnds P e.toUInt32 D values := by
      apply List.ext_getElem (by simp [chainEnds, hv])
      intro i h1 h2
      have hi : i < 80 := by simpa [chainEnds] using h2
      have hi' : i < values.length := by omega
      simp only [chainEnds, List.getElem_map, List.getElem_zipIdx, List.getElem_range,
        chain_eq, hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi',
        Option.getD_some, Nat.zero_add]
      rfl
    simp only [hs, ne_eq, not_true, ite_false, ite_true, Option.map_some]
    rw [_root_.HashSig.wotsLeaf, hends, wotsLeafHash, th_eq, address_eq]
    rfl
  · rw [ite_eq_right hs]
    simp only [ne_eq, hs, not_false_eq_true, ite_true, Option.map_none]

/-- **A node is the statement's** `treeNode` at layer and tree `0`. -/
theorem node_eq (P : List UInt8) (z j : Nat) (x : List UInt8) :
    _root_.HashSig.treeNode P 0 0 z j x = node P z j.toUInt32 x := by
  rw [_root_.HashSig.treeNode, th_eq, address_eq, node]
  rfl

/-- **`root`'s `path_fold` is the statement's climb** up the tree of key `e < 2^32`. -/
theorem root_eq (P : List UInt8) (e : Nat) (he : e < 2 ^ 32) (path : List (List UInt8))
    (leaf : List UInt8) :
    _root_.HashSig.climb (_root_.HashSig.treeNode P 0 0) leaf e path = root P e.toUInt32 path leaf := by
  rw [root, UInt32.toNat_ofNat', Nat.mod_eq_of_lt he]
  exact NativeRustc.Sphincs.climb_eq _ _ (node_eq P) _ _ _

end NativeRustc.Xmss
