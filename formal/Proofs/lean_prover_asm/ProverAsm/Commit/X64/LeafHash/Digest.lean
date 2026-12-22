module

public import ProverAsm.Commit.X64.LeafHash.Tile

/-!
# `LeafHasher::hash`: a tile's digests are the leaves'

`image_chunk`: slot `j` of a tile whose slots hold `image - kept` zeros then the last `kept` bytes
of row `j0 + j` is that row's leaf image (`leafImage`). `hashMany_tile`: `hash_many` of the tile is
the digests of those rows' images; `leafDigests_add`: the leaves' digests of `a + b` rows are those
of the first `a` then of the next `b`.
-/

namespace ProverAsm.Commit.X64.LeafHash

open NativeRustcX64 ProverAsm.Statement ProverAsm.Statement.Keccak

public section

theorem length_bytesOf {d : DataMem} {a : BitVec 64} {n : Nat} :
    (NativeRustcX64.bytesOf d a n).length = n := by
  simp [NativeRustcX64.bytesOf]

theorem getElem_bytesOf {d : DataMem} {a : BitVec 64} {n i : Nat}
    (h : i < (NativeRustcX64.bytesOf d a n).length) :
    (NativeRustcX64.bytesOf d a n)[i] = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  simp [NativeRustcX64.bytesOf]

theorem length_chunk {L : List UInt8} {len j : Nat} (h : (j + 1) * len ≤ L.length) :
    (chunk L len j).length = len := by
  rw [Nat.succ_mul] at h
  simp only [chunk, List.length_take, List.length_drop]
  omega

theorem getElem_chunk {L : List UInt8} {len j i : Nat} (h : i < (chunk L len j).length) :
    (chunk L len j)[i] = L[j * len + i]'(by
      simp only [chunk, List.length_take, List.length_drop] at h; omega) := by
  simp [chunk, List.getElem_take, List.getElem_drop]

/-- **Slot `j` of the tile is row `j0 + j`'s leaf image**: `image - kept` zeros, then the row's last
`kept` bytes. -/
theorem image_chunk {d m : DataMem} {tile rows : BitVec 64} {img rb K n N j0 j : Nat}
    (hK : K = min rb img) (hj : j < n) (hrow : (j0 + n) * rb ≤ N)
    (hz : ∀ b < img - K, d.get? (tile + BitVec.ofNat 64 (j * img + b)) = some 0)
    (hf : ∀ b < K, d.get? (tile + BitVec.ofNat 64 (j * img + (img - K) + b)) =
      m.get? (rows + BitVec.ofNat 64 ((j0 + j) * rb + (rb - K) + b))) :
    chunk (NativeRustcX64.bytesOf d tile (n * img)) img j =
      leafImage true rb img (chunk (NativeRustcX64.bytesOf m rows N) rb (j0 + j)) := by
  have hKi : K ≤ img := hK ▸ Nat.min_le_right _ _
  have hKr : K ≤ rb := hK ▸ Nat.min_le_left _ _
  have hjn : (j + 1) * img ≤ n * img := Nat.mul_le_mul_right _ hj
  have hrj : (j0 + j + 1) * rb ≤ N := Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hrow
  have hl1 : (chunk (NativeRustcX64.bytesOf d tile (n * img)) img j).length = img :=
    length_chunk (by rw [length_bytesOf]; exact hjn)
  have hl2 : (chunk (NativeRustcX64.bytesOf m rows N) rb (j0 + j)).length = rb :=
    length_chunk (by rw [length_bytesOf]; exact hrj)
  unfold leafImage
  simp only [ite_true, ← hK]
  apply List.ext_getElem
  · rw [hl1, List.length_append, List.length_replicate, List.length_drop, hl2]
    omega
  intro i h1 h2
  rw [getElem_chunk, getElem_bytesOf, List.getElem_append]
  split
  · rename_i hi
    rw [List.length_replicate] at hi
    rw [List.getElem_replicate, hz i hi]
    rfl
  · rename_i hi
    rw [List.length_replicate] at hi
    rw [List.getElem_drop, getElem_chunk, getElem_bytesOf]
    have := hf (i - (img - K)) (by rw [hl1] at h1; omega)
    rw [show j * img + (img - K) + (i - (img - K)) = j * img + i by omega] at this
    rw [this, List.length_replicate,
      show (j0 + j) * rb + (rb - K + (i - (img - K))) = (j0 + j) * rb + (rb - K) + (i - (img - K)) by
        omega]

/-- **`hash_many` of the tile** is the digests of rows `j0` to `j0 + n`. -/
theorem hashMany_tile {d m : DataMem} {tile rows : BitVec 64} {img rb K n N j0 : Nat} {st}
    (hK : K = min rb img) (hrow : (j0 + n) * rb ≤ N)
    (hz : ∀ j < n, ∀ b < img - K, d.get? (tile + BitVec.ofNat 64 (j * img + b)) = some 0)
    (hf : ∀ j < n, ∀ b < K, d.get? (tile + BitVec.ofNat 64 (j * img + (img - K) + b)) =
      m.get? (rows + BitVec.ofNat 64 ((j0 + j) * rb + (rb - K) + b))) :
    hashMany (NativeRustcX64.bytesOf d tile (n * img)) img st n =
      (List.range n).flatMap fun j => LeanVM.Protocol.KeccakHash.digestBytes
        (spongeFrom st (leafImage true rb img (chunk (NativeRustcX64.bytesOf m rows N) rb (j0 + j)))) := by
  unfold hashMany
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_range.mp hj
  rw [image_chunk hK hj' hrow (hz j hj') (hf j hj')]

/-- The leaves' digests of `a + b` rows: those of the first `a`, then of the next `b`. -/
theorem leafDigests_add {s : Bool} {r i : Nat} {st} {rows : List UInt8} {a b : Nat} :
    leafDigests s r i st rows (a + b) = leafDigests s r i st rows a ++
      (List.range b).flatMap fun j => LeanVM.Protocol.KeccakHash.digestBytes
        (spongeFrom st (leafImage s r i (chunk rows r (a + j)))) := by
  unfold leafDigests
  rw [List.range_add, List.flatMap_append, List.flatMap_map]

/-- Bytes at `a` then at `a + |xs|`. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  rw [List.getElem_append]
  split
  · exact hx i ‹_›
  · rename_i h
    rw [List.length_append] at hi
    have := hy (i - xs.length) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show xs.length + (i - xs.length) = i by omega] at this

end

end ProverAsm.Commit.X64.LeafHash
