module

public import Spec.Prover.Run

/-!
# The Merkle leaf hasher, as the Rust hashes

`LeafHasher` (`crates/prover/pcs/src/merkle.rs`): leaf `i` is `zeros(leaf - row) ‖ row_i` (in
bytes), of which only the row's last `data` bytes may be nonzero. The leading zero blocks of every
leaf, `(leaf - data) / RATE` of them, are one sponge state, `zero_prefix_state`, absorbed once
(`zeroPrefix`); each leaf hashes from it the rest of its image, `leaf - zero_blocks·RATE` bytes:
the row itself where that is the row (`Direct`), else the row's last bytes zero-extended or cut to
that length in a staging tile (`Staged`, `Tile::extend`). `hash_from_state` absorbs the image's
whole blocks, then its padded last block (`hashFromState`).

`leafHash_eq` proves the leaf's digest the specification's Keccak-256 of the whole leaf, over any
permutation, so it is `leafDigestsM`'s on the committed word.
-/

@[expose] public section

namespace ProverAsm.Model.Merkle

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

variable (π : KeccakState → KeccakState)

/-- `state` permuted `n` times: `zero_prefix_state`'s loop, `for _ in 0..n { keccak_f(&mut state) }`. -/
def permuteTimes : Nat → KeccakState → KeccakState
  | 0, s => s
  | n + 1, s => permuteTimes n (π s)

/-- `zero_prefix_state(n)`: the zero state permuted `n` times, the state after `n` zero blocks. -/
def zeroPrefix (n : Nat) : KeccakState := permuteTimes π n (Vector.replicate 25 0)

/-- `hash_from_state(data, state)`: the whole blocks of `data` and its padded last block absorbed
from `state`, the first four lanes. -/
def hashFromState (state : KeccakState) (data : List UInt8) : Digest256 :=
  let s := Id.run (absorbWith (m := Id) π (data.length / rate) state data)
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

/-- `LeafHasher`: the row's length, the image's and the zero blocks shared by every leaf, in
bytes. -/
structure LeafHasher where
  rowBytes : Nat
  image : Nat
  zeroBlocks : Nat

/-- `LeafHasher::new(row_bytes, data_bytes, leaf_bytes)`. -/
def LeafHasher.new (rowBytes dataBytes leafBytes : Nat) : LeafHasher :=
  let zb := (leafBytes - dataBytes) / rate
  ⟨rowBytes, leafBytes - zb * rate, zb⟩

/-- The image a leaf is hashed from: the row where it is the image's length (`Direct`), else the
row's last `min(row, image)` bytes at the end of a zeroed slot of the image's length (`Staged`). -/
def LeafHasher.imageOf (h : LeafHasher) (row : List UInt8) : List UInt8 :=
  if h.image = h.rowBytes then row
  else
    let kept := min h.rowBytes h.image
    List.replicate (h.image - kept) 0 ++ row.drop (h.rowBytes - kept)

/-- `LeafHasher::hash` of one row: its image hashed from the zero prefix's state. -/
def LeafHasher.hash (h : LeafHasher) (row : List UInt8) : Digest256 :=
  hashFromState π (zeroPrefix π h.zeroBlocks) (h.imageOf row)

/-! ## The leaf's digest is the specification's -/

theorem getD_replicate_zero (n j : Nat) : (List.replicate n (0 : UInt8)).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem foldl_or_zero (ks : List Nat) (acc : UInt64) :
    ks.foldl (fun acc k ↦ acc ||| (0 : UInt8).toUInt64 <<< (8 * k).toUInt64) acc = acc := by
  induction ks generalizing acc with
  | nil => rfl
  | cons k ks ih => rw [List.foldl_cons, ih]; simp

theorem littleEndianLane_zeros (n i : Nat) : littleEndianLane (List.replicate n 0) i = 0 := by
  unfold littleEndianLane
  simp only [getD_replicate_zero]
  exact foldl_or_zero _ 0

theorem absorbBlock_zeros (s : KeccakState) :
    absorbBlockWith (m := Id) π s (List.replicate rate 0) = π s := by
  have h : (Vector.ofFn fun i : Fin 25 ↦ if i.val < 17 then
      Keccak.lane s i ^^^ littleEndianLane (List.replicate rate 0) i else Keccak.lane s i) = s := by
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, littleEndianLane_zeros, UInt64.xor_zero, ite_self]
    simp [Keccak.lane, hi]
  unfold absorbBlockWith
  exact congrArg π h

/-- **Absorbing zero blocks first is starting from the state they leave.** -/
theorem absorbWith_zeros (zb : Nat) :
    ∀ (k : Nat) (s : KeccakState) (img : List UInt8),
      absorbWith (m := Id) π (zb + k) s (List.replicate (zb * rate) 0 ++ img) =
        absorbWith (m := Id) π k (permuteTimes π zb s) img := by
  induction zb with
  | zero => intro k s img; simp [permuteTimes]
  | succ zb ih =>
    intro k s img
    rw [show zb + 1 + k = (zb + k) + 1 by omega]
    have hsplit : List.replicate ((zb + 1) * rate) (0 : UInt8) ++ img =
        List.replicate rate 0 ++ (List.replicate (zb * rate) 0 ++ img) := by
      rw [Nat.succ_mul, Nat.add_comm, ← List.replicate_append_replicate, List.append_assoc]
    have htake : (List.replicate ((zb + 1) * rate) (0 : UInt8) ++ img).take rate =
        List.replicate rate 0 := by
      rw [hsplit, List.take_left' (by simp)]
    have hdrop : (List.replicate ((zb + 1) * rate) (0 : UInt8) ++ img).drop rate =
        List.replicate (zb * rate) 0 ++ img := by
      rw [hsplit, List.drop_left' (by simp)]
    rw [absorbWith, htake, hdrop]
    show absorbWith (m := Id) π (zb + k) (absorbBlockWith (m := Id) π s _) _ = _
    rw [absorbBlock_zeros, ih]
    rfl

/-- A leaf whose first `zb` blocks are zeros hashes from the zero prefix's state. -/
theorem keccak256With_zeroPrefix (zb : Nat) (img : List UInt8) :
    Id.run (keccak256With (m := Id) π (List.replicate (zb * rate) 0 ++ img)) =
      hashFromState π (zeroPrefix π zb) img := by
  have hl : (List.replicate (zb * rate) (0 : UInt8) ++ img).length / rate = zb + img.length / rate := by
    simp only [List.length_append, List.length_replicate]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < rate), Nat.add_comm]
  simp only [keccak256With, hashFromState, zeroPrefix]
  rw [hl, absorbWith_zeros]
  rfl

/-- **`LeafHasher::new(row, data, leaf)` hashes a row to the Keccak-256 of its leaf**,
`zeros(leaf - row) ‖ row`, when only its last `data` bytes may be nonzero. -/
theorem leafHash_eq (rowBytes dataBytes leafBytes : Nat) (hd : dataBytes ≤ rowBytes)
    (hr : rowBytes ≤ leafBytes) (row : List UInt8) (hlen : row.length = rowBytes)
    (hzero : row.take (rowBytes - dataBytes) = List.replicate (rowBytes - dataBytes) 0) :
    (LeafHasher.new rowBytes dataBytes leafBytes).hash π row =
      Id.run (keccak256With (m := Id) π (List.replicate (leafBytes - rowBytes) 0 ++ row)) := by
  obtain ⟨zb, hzbdef⟩ : ∃ zb, (leafBytes - dataBytes) / rate = zb := ⟨_, rfl⟩
  have hzb : zb * rate ≤ leafBytes - dataBytes := hzbdef ▸ Nat.div_mul_le_self _ _
  -- The leaf is the zero blocks, then the image.
  have hleaf : List.replicate (leafBytes - rowBytes) (0 : UInt8) ++ row =
      List.replicate (zb * rate) 0 ++ (LeafHasher.new rowBytes dataBytes leafBytes).imageOf row := by
    have hrow : row = List.replicate (rowBytes - dataBytes) 0 ++ row.drop (rowBytes - dataBytes) := by
      conv => lhs; rw [← List.take_append_drop (rowBytes - dataBytes) row]
      rw [hzero]
    have hcongr : ∀ {n m : Nat} (l : List UInt8), n = m →
        List.replicate n (0 : UInt8) ++ l = List.replicate m 0 ++ l := fun _ h ↦ by rw [h]
    simp only [LeafHasher.imageOf, LeafHasher.new, hzbdef]
    by_cases him : leafBytes - zb * rate = rowBytes
    · simp only [him, ↓reduceIte]
      exact hcongr row (by omega)
    · simp only [him, ↓reduceIte]
      by_cases hk : rowBytes ≤ leafBytes - zb * rate
      · rw [Nat.min_eq_left hk, Nat.sub_self, List.drop_zero, ← List.append_assoc,
          List.replicate_append_replicate]
        exact hcongr row (by omega)
      · rw [Nat.min_eq_right (by omega), Nat.sub_self, List.replicate_zero, List.nil_append]
        have hsplit : row.drop (rowBytes - (leafBytes - zb * rate)) =
            List.replicate (rowBytes - dataBytes - (rowBytes - (leafBytes - zb * rate))) 0 ++
              row.drop (rowBytes - dataBytes) := by
          conv => lhs; rw [hrow]
          rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate]
        conv => lhs; rw [hrow]
        rw [hsplit]
        simp only [← List.append_assoc, List.replicate_append_replicate]
        exact hcongr _ (by omega)
  rw [hleaf, keccak256With_zeroPrefix]
  simp only [LeafHasher.hash, LeafHasher.new, hzbdef]

end ProverAsm.Model.Merkle

end
