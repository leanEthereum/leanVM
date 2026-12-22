module

public import ProverAsm.Model.Keccak.Sponge.Many

/-!
# The Merkle leaves of a block of rows, as the Rust hashes them

`LeafHasher::hash(rows, out)` (`crates/prover/pcs/src/merkle.rs`) hashes one leaf per row with
`hash_many_from_state_uninit` from the zero prefix's state (`zero_prefix_state`). Where the leaf's
image is the row (`Direct`), it hashes the rows in place. Else (`Staged`) it stages the rows in a
tile of `STAGE_TILE_BYTES` (`Tile`, zeroed once, then reused) a chunk at a time, `per_tile` rows
(whole batches of `lanes()` hashes, four on this tier), each row's last `min(row, image)` bytes at
the end of its own `image`-byte slot (`Tile::extend`, `extend`); the bytes before them are never
written, so they stay zero. `hashLeaves` is that call over a flat buffer of `n` rows.

The per-row hasher is the Merkle model's `LeafHasher` (`Merkle.LeafHasher.hash`, whose
`leafHash_eq` proves it the specification's Keccak-256 of the leaf). `hashLeaves_eq` proves the
batched call writes, for each row, the bytes of that hash over `keccakF1600`.
-/

@[expose] public section

namespace ProverAsm.Model.Keccak.Sponge

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- `STAGE_TILE_BYTES`: the staging tile, `16 << 10` bytes. -/
def stageTileBytes : Nat := 16 * 1024

/-- `Tile::extend(rows, row_bytes, image)` on the tile `tile` (byte `p` at `tile p`): row `i`'s
last `kept = min(row_bytes, image)` bytes written at the end of slot `i`, `image` bytes from
`i * image`; the tile after it and the slots of the rows. -/
def extend (tile : Nat → UInt8) (rows : List UInt8) (rowBytes image : Nat) :
    (Nat → UInt8) × List UInt8 :=
  let n := rows.length / rowBytes
  let kept := min rowBytes image
  let tile' := fun p ↦
    if p < n * image ∧ image - kept ≤ p % image then
      rows.getD (p / image * rowBytes + (rowBytes - kept) + (p % image - (image - kept))) 0
    else tile p
  (tile', (List.range (n * image)).map tile')

/-- `per_tile`: the rows a tile holds, rounded down to whole batches of `lanes` when it holds a
batch. -/
def perTile (image lanes : Nat) : Nat :=
  let p := stageTileBytes / image
  if p ≥ lanes then p / lanes * lanes else p

/-- One chunk of the staged loop: chunk `c` of `per` rows staged in the tile and hashed. -/
def stagedStep (h : Merkle.LeafHasher) (state : KeccakState) (rows : List UInt8) (n per : Nat)
    (acc : (Nat → UInt8) × List UInt8) (c : Nat) : (Nat → UInt8) × List UInt8 :=
  let staged := extend acc.1 ((rows.drop (c * per * h.rowBytes)).take (per * h.rowBytes)) h.rowBytes h.image
  (staged.1, acc.2 ++ hashManyFromStateUninit staged.2 h.image state (min per (n - c * per)))

/-- `LeafHasher::hash(rows, out)` on `n` rows of `rowBytes` bytes. -/
def hashLeaves (h : Merkle.LeafHasher) (rows : List UInt8) (n : Nat) : List UInt8 :=
  let state := zeroPrefixState h.zeroBlocks
  if h.image = h.rowBytes then hashManyFromStateUninit rows h.rowBytes state n
  else
    let per := perTile h.image 4
    ((List.range ((n + per - 1) / per)).foldl (stagedStep h state rows n per) (fun _ ↦ 0, [])).2

/-! ## The leaves are the leaf hasher's -/

theorem slot_div_mod {L i q : Nat} (hq : q < L) : (i * L + q) / L = i ∧ (i * L + q) % L = q := by
  have hL : 0 < L := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hq, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

theorem map_range_mul {α : Type} (g : Nat → α) (L : Nat) :
    ∀ m, (List.range (m * L)).map g = (List.range m).flatMap fun i ↦ (List.range L).map fun q ↦ g (i * L + q)
  | 0 => by simp
  | m + 1 => by
    rw [Nat.succ_mul, List.range_add, List.map_append, map_range_mul g L m, List.range_succ,
      List.flatMap_append, List.map_map]
    simp [Function.comp_def]

theorem length_flatMap_range {α : Type} (f : Nat → List α) (L : Nat) :
    ∀ m, (∀ i < m, (f i).length = L) → ((List.range m).flatMap f).length = m * L
  | 0, _ => by simp
  | m + 1, hf => by
    rw [List.range_succ, List.flatMap_append, List.length_append,
      length_flatMap_range f L m fun i hi ↦ hf i (by omega), List.flatMap_singleton, hf m (by omega),
      Nat.succ_mul]

/-- Input `i` of slots of `L` bytes laid end to end is slot `i`. -/
theorem input_flatMap (f : Nat → List UInt8) (L : Nat) :
    ∀ m, (∀ i < m, (f i).length = L) → ∀ i, i < m → input ((List.range m).flatMap f) L i = f i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | m + 1, hf, i, h => by
    have hlen : ((List.range m).flatMap f).length = m * L :=
      length_flatMap_range f L m fun i hi ↦ hf i (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases him : i < m
    · rw [← input_flatMap f L m (fun j hj ↦ hf j (by omega)) i him, input, input,
        List.drop_append_of_le_length (by
        rw [hlen]; exact Nat.mul_le_mul_right _ (Nat.le_of_lt him)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hlen, ← Nat.sub_mul]
          exact Nat.le_mul_of_pos_left _ (by omega))]
    · have : i = m := by omega
      subst this
      rw [input, List.drop_left' (by rw [hlen]), List.take_of_length_le (Nat.le_of_eq (hf i (by omega)))]

/-- A row's slot: its last `min(row, image)` bytes at the end of `image` zero bytes. -/
def slotOf (rowBytes image : Nat) (row : List UInt8) : List UInt8 :=
  List.replicate (image - min rowBytes image) 0 ++ row.drop (rowBytes - min rowBytes image)

/-- The tile's bytes before each slot's row are zero. -/
def ZeroPrefixes (tile : Nat → UInt8) (rowBytes image : Nat) : Prop :=
  ∀ p, p % image < image - min rowBytes image → tile p = 0

theorem extend_zeroPrefixes {tile : Nat → UInt8} {rowBytes image : Nat}
    (h : ZeroPrefixes tile rowBytes image) (rows : List UInt8) :
    ZeroPrefixes (extend tile rows rowBytes image).1 rowBytes image := by
  intro p hp
  simp only [extend]
  rw [ite_eq_right (fun h' ↦ absurd h'.2 (by omega))]
  exact h p hp

/-- **`Tile::extend` lays out each row's slot**, from a tile whose bytes before the slots' rows are
zero. -/
theorem extend_snd {tile : Nat → UInt8} {rowBytes image : Nat} (hr : 0 < rowBytes) (hi : 0 < image)
    (h : ZeroPrefixes tile rowBytes image) (rows : List UInt8) (m : Nat)
    (hlen : rows.length = m * rowBytes) :
    (extend tile rows rowBytes image).2 = (List.range m).flatMap fun i ↦ slotOf rowBytes image (input rows rowBytes i) := by
  have hn : rows.length / rowBytes = m := by rw [hlen, Nat.mul_div_cancel _ hr]
  simp only [extend, hn]
  rw [map_range_mul]
  refine congrArg List.flatten (List.map_congr_left fun i hi' ↦ ?_)
  have him : i < m := List.mem_range.mp hi'
  have hinput : (input rows rowBytes i).length = rowBytes := by
    simp only [input, List.length_take, List.length_drop, hlen]
    have : (i + 1) * rowBytes ≤ m * rowBytes := Nat.mul_le_mul_right _ him
    rw [Nat.succ_mul] at this
    omega
  apply List.ext_getElem
  · simp [slotOf, hinput]
    omega
  intro q hq1 hq2
  have hq : q < image := by simpa using hq1
  obtain ⟨hdiv, hmod⟩ := slot_div_mod (i := i) hq
  have hlt : i * image + q < m * image := by
    have : (i + 1) * image ≤ m * image := Nat.mul_le_mul_right _ him
    rw [Nat.succ_mul] at this
    omega
  simp only [List.getElem_map, List.getElem_range, hdiv, hmod, slotOf]
  by_cases hk : image - min rowBytes image ≤ q
  · rw [ite_eq_left ⟨hlt, hk⟩, List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, List.getElem_drop, input, List.getElem_take]
    have hb : i * rowBytes + (rowBytes - min rowBytes image) + (q - (image - min rowBytes image)) <
        rows.length := by
      have : (i + 1) * rowBytes ≤ m * rowBytes := Nat.mul_le_mul_right _ him
      rw [Nat.succ_mul] at this
      omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    congr 1
    omega
  · rw [ite_eq_right (fun h' ↦ hk h'.2), List.getElem_append_left (by simp; omega),
      List.getElem_replicate]
    exact h _ (by rw [hmod]; omega)

/-- The staged image of a row is the Merkle model's `imageOf`. -/
theorem slotOf_eq (h : Merkle.LeafHasher) (hs : h.image ≠ h.rowBytes) (row : List UInt8) :
    slotOf h.rowBytes h.image row = h.imageOf row := by
  simp [Merkle.LeafHasher.imageOf, hs, slotOf]

theorem length_slotOf (rowBytes image : Nat) (row : List UInt8) (hrow : row.length = rowBytes) :
    (slotOf rowBytes image row).length = image := by
  simp only [slotOf, List.length_append, List.length_replicate, List.length_drop, hrow]
  omega

/-- The leaf hash of row `i` of `rows`, as bytes. -/
def leafBytes (h : Merkle.LeafHasher) (rows : List UInt8) (i : Nat) : List UInt8 :=
  digestBytes (h.hash keccakF1600 (input rows h.rowBytes i))

/-- After `k` chunks, the leaves of the rows they hold, and a tile with zero prefixes. -/
theorem stagedSteps (h : Merkle.LeafHasher) (hs : h.image ≠ h.rowBytes) (hr : 0 < h.rowBytes)
    (hi : 0 < h.image) (rows : List UInt8) (n per : Nat) (hper : 0 < per)
    (hlen : rows.length = n * h.rowBytes) :
    ∀ k, k * per ≤ n + per - 1 →
      ZeroPrefixes ((List.range k).foldl (stagedStep h (zeroPrefixState h.zeroBlocks) rows n per)
          (fun _ ↦ 0, [])).1 h.rowBytes h.image ∧
        ((List.range k).foldl (stagedStep h (zeroPrefixState h.zeroBlocks) rows n per)
          (fun _ ↦ 0, [])).2 = (List.range (min n (k * per))).flatMap (leafBytes h rows)
  | 0, _ => ⟨fun _ _ ↦ rfl, by simp⟩
  | k + 1, hk => by
    obtain ⟨hz, hout⟩ := stagedSteps h hs hr hi rows n per hper hlen k (by
      rw [Nat.succ_mul] at hk; omega)
    have hkn : k * per < n := by rw [Nat.succ_mul] at hk; omega
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize ((List.range k).foldl (stagedStep h (zeroPrefixState h.zeroBlocks) rows n per)
      (fun _ ↦ 0, [])) = acc at hz hout
    -- The chunk's rows: `m` of them, rows `k * per + i` of the block.
    let m := min per (n - k * per)
    have hchunk : ((rows.drop (k * per * h.rowBytes)).take (per * h.rowBytes)).length =
        m * h.rowBytes := by
      simp only [List.length_take, List.length_drop, hlen, m]
      rw [← Nat.sub_mul]
      by_cases hle : per ≤ n - k * per
      · rw [Nat.min_eq_left hle, Nat.min_eq_left (Nat.mul_le_mul_right _ hle)]
      · rw [Nat.min_eq_right (Nat.mul_le_mul_right _ (by omega : n - k * per ≤ per)),
          Nat.min_eq_right (by omega : n - k * per ≤ per)]
    have hrow : ∀ i, i < m →
        input ((rows.drop (k * per * h.rowBytes)).take (per * h.rowBytes)) h.rowBytes i =
          input rows h.rowBytes (k * per + i) := fun i hi' ↦
      input_group rows per h.rowBytes k i (by omega)
    have hrowlen : ∀ i, i < m → (input rows h.rowBytes (k * per + i)).length = h.rowBytes := by
      intro i hi'
      simp only [input, List.length_take, List.length_drop, hlen]
      have : (k * per + i + 1) * h.rowBytes ≤ n * h.rowBytes := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
    constructor
    · exact extend_zeroPrefixes hz _
    · simp only [stagedStep]
      have hslot : ∀ i < m, (slotOf h.rowBytes h.image
          (input ((rows.drop (k * per * h.rowBytes)).take (per * h.rowBytes)) h.rowBytes i)).length =
            h.image := fun i hi' ↦ by
        rw [hrow i hi', length_slotOf _ _ _ (hrowlen i hi')]
      rw [hout, extend_snd hr hi hz _ m hchunk,
        hashManyFromStateUninit_eq _ _ _ _ (length_flatMap_range _ _ m hslot)]
      -- The chunk's digests, one per row.
      have hdig : ((List.range m).flatMap fun i ↦ digestBytes (Merkle.hashFromState keccakF1600
          (zeroPrefixState h.zeroBlocks) (input ((List.range m).flatMap fun i ↦ slotOf h.rowBytes h.image
            (input ((rows.drop (k * per * h.rowBytes)).take (per * h.rowBytes)) h.rowBytes i)) h.image i))) =
          (List.range m).flatMap fun i ↦ leafBytes h rows (k * per + i) := by
        refine congrArg List.flatten (List.map_congr_left fun i hi' ↦ ?_)
        have him := List.mem_range.mp hi'
        rw [input_flatMap _ h.image m hslot i him]
        rw [hrow i him, slotOf_eq h hs, leafBytes, Merkle.LeafHasher.hash, zeroPrefixState_eq]
      rw [hdig, show min n ((k + 1) * per) = min n (k * per) + m by
        rw [Nat.succ_mul]; simp only [m]; omega, List.range_add, List.flatMap_append, List.flatMap_map]
      rw [Nat.min_eq_right (Nat.le_of_lt hkn)]

/-- **`LeafHasher::hash` writes, for each of the `n` rows, the bytes of the Merkle model's leaf
hash** over `keccakF1600`, for a hasher with rows of `0 < rowBytes` bytes and an image of
`0 < image ≤ STAGE_TILE_BYTES` bytes (the Rust asserts both). -/
theorem hashLeaves_eq (h : Merkle.LeafHasher) (hr : 0 < h.rowBytes) (hi : 0 < h.image)
    (ht : h.image ≤ stageTileBytes) (rows : List UInt8) (n : Nat) (hlen : rows.length = n * h.rowBytes) :
    hashLeaves h rows n = (List.range n).flatMap (leafBytes h rows) := by
  unfold hashLeaves
  split
  · rename_i hd
    rw [hashManyFromStateUninit_eq _ _ _ _ hlen]
    refine congrArg List.flatten (List.map_congr_left fun i _ ↦ ?_)
    rw [leafBytes, Merkle.LeafHasher.hash, Merkle.LeafHasher.imageOf, ite_eq_left hd,
      zeroPrefixState_eq]
  · rename_i hs
    have hper : 0 < perTile h.image 4 := by
      have : 1 ≤ stageTileBytes / h.image := (Nat.le_div_iff_mul_le hi).mpr (by omega)
      dsimp only [perTile]
      split
      · exact Nat.mul_pos (Nat.div_pos (by omega) (by decide)) (by decide)
      · omega
    have hceil : (n + perTile h.image 4 - 1) / perTile h.image 4 * perTile h.image 4 ≤
        n + perTile h.image 4 - 1 := Nat.div_mul_le_self _ _
    rw [(stagedSteps h hs hr hi rows n _ hper hlen _ hceil).2]
    congr 2
    apply Nat.min_eq_left
    have := Nat.lt_div_mul_add (a := n + perTile h.image 4 - 1) hper
    omega

end ProverAsm.Model.Keccak.Sponge

end
