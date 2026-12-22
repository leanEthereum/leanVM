module

public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Model.Merkle.Complete.Written
public import Native.Keccak.Lanes

/-!
# `MerkleBuilder::absorb`: `LeafHasher::hash`'s contract on the model

`LeafHasher::hash`'s contract (`LeafHashPost`) states the leaves' bytes on the hasher's shape read from memory:
its state's 200 bytes as lanes and the rows' bytes. On the builder's hasher these are the model's: the state
`BuilderAt` holds is the zero prefix's (`lanesOf_stateBytes`), and leaf `i` of the rows' bytes is the model's
hash of row `i` of `rowsOf` (`leafDigest_row`). The model's `hashLeaves` sets exactly the block's leaves
(`hashLeaves_nodes`); the contract's bytes are read a digest at a time (`bytesAt_flatMap_range`).
-/

namespace ProverAsm.Commit.X64.Absorb

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak
open NativeRustcX64 (BytesAt bytesOf)

@[expose] public section

/-- **The `w` bytes of item `i`** of items of `w` bytes each laid end to end. -/
theorem bytesAt_flatMap_range {d : DataMem} {a : BitVec 64} {f : Nat → List UInt8} {n w : Nat}
    (hf : ∀ i, (f i).length = w) (h : BytesAt d a ((List.range n).flatMap f)) {i : Nat} (hi : i < n) :
    BytesAt d (a + BitVec.ofNat 64 (w * i)) (f i) := by
  intro t ht
  have ht' : t < w := hf i ▸ ht
  obtain ⟨m, rfl⟩ : ∃ m, n = i + 1 + m := ⟨n - (i + 1), by omega⟩
  have hsplit : (List.range (i + 1 + m)).flatMap f =
      (List.range i).flatMap f ++ (f i ++ ((List.range m).map (i + 1 + ·)).flatMap f) := by
    rw [List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
  have hlen : ((List.range i).flatMap f).length = w * i := by
    rw [List.length_flatMap, List.map_congr_left (fun j _ => hf j)]
    simp [Nat.mul_comm]
  have hlt : w * i + t < ((List.range (i + 1 + m)).flatMap f).length := by
    rw [hsplit, List.length_append, List.length_append, hlen, hf i]
    omega
  have hget : ((List.range (i + 1 + m)).flatMap f)[w * i + t]? = (f i)[t]? := by
    rw [hsplit, List.getElem?_append_right (by rw [hlen]; omega), hlen,
      show w * i + t - w * i = t by omega, List.getElem?_append_left ht]
  rw [List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem ht] at hget
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ hlt, Option.some.inj hget]

/-- The bytes memory holds are what `bytesOf` reads. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : BytesAt d a l) :
    bytesOf d a l.length = l := by
  apply List.ext_getElem (by simp [bytesOf])
  intro i h1 h2
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

variable {π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState}

/-- **`hashLeaves` sets the block's leaves**, leaf `first + i` the hash of row `i`, and no other node. -/
theorem hashLeaves_nodes (st : Builder) (first : Nat) (rows : List (List UInt8)) (j i : Nat) :
    (st.hashLeaves π first rows).nodes j i =
      if j = 0 ∧ first ≤ i ∧ i < first + rows.length then some (st.leaves.hash π (rows.getD (i - first) []))
      else st.nodes j i := by
  rw [Builder.hashLeaves_eq]
  suffices key : ∀ n, ((List.range n).foldl (Builder.leafStep π first rows) st).leaves = st.leaves ∧
      ((List.range n).foldl (Builder.leafStep π first rows) st).nodes j i =
        if j = 0 ∧ first ≤ i ∧ i < first + n then some (st.leaves.hash π (rows.getD (i - first) []))
        else st.nodes j i from (key rows.length).2
  intro n
  induction n with
  | zero => simp only [List.range_zero, List.foldl_nil, true_and]; split <;> first | rfl | omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hl, hn⟩ := ih
    refine ⟨hl, ?_⟩
    simp only [Builder.leafStep, Builder.setNode]
    by_cases hc : j = 0 ∧ i = first + n
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [true_and, ite_true, hl]
      rw [ite_eq_left ⟨Nat.le_add_right _ _, by omega⟩, show first + n - first = n by omega]
    · rw [ite_eq_right hc, hn]
      by_cases h0 : j = 0 ∧ first ≤ i ∧ i < first + n
      · rw [ite_eq_left h0, ite_eq_left ⟨h0.1, h0.2.1, by omega⟩]
      · rw [ite_eq_right h0, ite_eq_right (fun h' => by omega)]

/-- **The lanes of a state's bytes are the state.** -/
theorem lanesOf_stateBytes (s : KeccakState) : lanesOf (stateBytes s) = s := by
  apply Vector.ext
  intro i hi
  rw [lanesOf, Vector.getElem_ofFn]
  show littleEndianLane (Native.Keccak.wordsBytes s.toList) i = s[i]
  rw [Native.Keccak.Proof.littleEndianLane_wordsBytes, List.getD_eq_getElem?_getD, Vector.getElem?_toList,
    Vector.getElem?_eq_getElem hi, Option.getD_some]

/-- **Leaf `i` of the rows' bytes is the model's hash of row `i`**: the contract's image of the `i`th chunk,
hashed from the zero prefix's state, is the model's `LeafHasher.hash` of `rowsOf`'s row `i`. -/
theorem leafDigest_row (h : LeafHasher) (xs : List K) {i : Nat}
    (hi : i < (rowsOf h.rowBytes xs).length) :
    spongeFrom (zeroPrefix keccakF1600 h.zeroBlocks)
        (leafImage (decide (h.image ≠ h.rowBytes)) h.rowBytes h.image (chunk (xs.flatMap K.toBytes) h.rowBytes i)) =
      h.hash keccakF1600 ((rowsOf h.rowBytes xs).getD i []) := by
  have hrow : (rowsOf h.rowBytes xs).getD i [] = chunk (xs.flatMap K.toBytes) h.rowBytes i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [rowsOf, List.getElem_map, List.getElem_range, chunk]
  rw [hrow, LeafHasher.hash, LeafHasher.imageOf]
  by_cases hs : h.image = h.rowBytes
  · rw [ite_eq_left hs, decide_eq_false (fun h' => h' hs), leafImage, ite_eq_right Bool.false_ne_true]
    rfl
  · rw [ite_eq_right hs, decide_eq_true hs, leafImage, ite_eq_left rfl]
    rfl

end

end ProverAsm.Commit.X64.Absorb
