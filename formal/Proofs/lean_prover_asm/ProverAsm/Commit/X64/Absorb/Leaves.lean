module

public import ProverAsm.Contract.Commit.Merkle
public import Native.Keccak.Lanes

/-!
# `MerkleBuilder::absorb`: `LeafHasher::hash`'s contract on the model

`LeafHasher::hash`'s contract (`LeafHashPost`) states the leaves' bytes on the hasher's shape read from memory:
its state's 200 bytes as lanes and the rows' bytes. On the builder's hasher these are the model's: the state
`BuilderAt` holds is the zero prefix's (`lanesOf_stateBytes`), and leaf `i` of the rows' bytes is the model's
hash of row `i` of `rowsOf` (`leafDigest_row`).
-/

namespace ProverAsm.Commit.X64.Absorb

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Statement.Keccak

@[expose] public section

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
