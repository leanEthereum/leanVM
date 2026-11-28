/-
  LeanVM.Guest.Image.Cols

  The core IR's image as columns: a lane per position for a field of its record, and a lane per
  value occurrence.
-/

module

public import LeanVM.Guest.Image.Read
public import LeanVM.Guest.Packed.TreeCol
public import LeanVM.Guest.Packed.Chunks

/-!
# The image's columns

A columnar check reads the core IR's image (`record g`, `LeanVM.Guest.Image`) as columns of 64-bit
lanes, in chunks:

* **Position columns.** `posCol F k b` is chunk `b` of the column of `F (record g)` over the
  positions `g`, `2^k` to a chunk: lane `j` is `F (record (2^k·b + j)) % 2^64` (`lane_posCol`), a
  fold of the range tree's block of `2^k` records (`RTree.col`). A column given as literal
  chunks `C` (`Image/Gen/Pos*`, each chunk equal to its `posCol` by the kernel) reads
  `Chunks.lane C 64 (2^k) g = F (record g) % 2^64` at every position `g < posN` (`lane_cols`).
* **Occurrence columns.** `occCol c G k b` is the column of the runs `G r 0, …, G r (c r - 1)` of
  the records `r` of block `b` (`2^k` positions) in order, with its number of lanes: the list
  `RTree.occs 64 c G (block k b)` packed (`occCol_spec`). With `c = Rec.nv` and `G = occLane`,
  a lane per value occurrence `(g, i)`, `i < nv g`, in order of `(g, i)`: `occLane` holds `g`,
  `i`, value `i` and the kind (`occ_g`, `occ_i`, `occ_v`, `occ_kind`).

`core_ok`: the range tree is complete, so every block is a subtree (`RTree.sub_spec`).
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Packed

@[expose] public section

/-- The image's positions: the range tree's leaves, the records then zeros. -/
noncomputable def posN : ℕ := 2 * Gen.coreHalf

/-- Chunk `b` of the column of `F` of the records, `2^k` positions to a chunk (`lane_posCol`). -/
noncomputable def posCol (F : ℕ → ℕ) (k b : ℕ) : ℕ :=
  RTree.col 64 F (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b)) (2 ^ k / 2)

/-- The records of block `b` of `2^k` positions, in order. -/
noncomputable def block (k b : ℕ) : List ℕ := (List.range (2 ^ k)).map fun j ↦ record (2 ^ k * b + j)

/-- The column of the runs `G r i`, `i < c r`, of the records `r` of block `b` of `2^k` positions, and
its number of lanes (`occCol_spec`). -/
noncomputable def occCol (c : ℕ → ℕ) (G : ℕ → ℕ → ℕ) (k b : ℕ) : ℕ × ℕ :=
  RTree.occ 64 c G (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b))

/-- A value occurrence's lane: the record's position (bits 0 to 20), the occurrence's index `i` (20 to 32),
own value `i` (32 to 52) and the record's kind (52 to 57) (`occLane_fields`). -/
def occLane (r i : ℕ) : ℕ :=
  Nat.add (Nat.add (Rec.pos r) (Nat.mul 1048576 i))
    (Nat.add (Nat.mul 4294967296 (Rec.val r i)) (Nat.mul 4503599627370496 (Rec.kind r)))

/-! ## The range tree -/

/-- **The range tree is complete.** -/
theorem core_ok : RTree.treeOk Gen.core Gen.coreHalf = true := by decide +kernel

theorem core_complete : ∃ d, RTree.Complete d Gen.core ∧ Gen.coreHalf = 2 ^ d / 2 ∧ posN = 2 ^ d := by
  obtain ⟨d, hc, hh⟩ := RTree.treeOk_complete _ _ core_ok
  refine ⟨d, hc, hh, ?_⟩
  have hpos : 0 < Gen.coreHalf := by decide
  rcases d with _ | d
  · simp at hh; omega
  · rw [posN, hh, Nat.pow_succ, Nat.mul_div_cancel _ (by decide), Nat.mul_comm]

theorem sub_block {k b : ℕ} (hb : 2 ^ k * (b + 1) ≤ posN) :
    ∃ d, k ≤ d ∧ RTree.Complete k (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b)) ∧
      ∀ j < 2 ^ k, RTree.chunk (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b)) (2 ^ k / 2) j = record (2 ^ k * b + j) := by
  obtain ⟨d, hc, hh, hN⟩ := core_complete
  have hkd : k ≤ d := by
    by_contra h
    have : 2 ^ (d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.mul_succ] at hb; rw [Nat.pow_succ] at this
    have := Nat.one_le_two_pow (n := d); omega
  have hlt : 2 ^ k * b < 2 ^ d := by rw [Nat.mul_succ] at hb; have := Nat.one_le_two_pow (n := k); omega
  obtain ⟨c1, c2⟩ := RTree.sub_spec d Gen.core hc k hkd (2 ^ k * b) (Nat.dvd_mul_right _ _) hlt
  rw [← hh] at c1 c2
  exact ⟨d, hkd, c1, fun j hj ↦ c2 j hj⟩

/-- A block of `2^k` positions inside the image. -/
theorem block_le {k b : ℕ} (hk : 2 ^ k ≤ posN) (hb : b < posN / 2 ^ k) : 2 ^ k * (b + 1) ≤ posN := by
  obtain ⟨d, -, -, hN⟩ := core_complete
  have hkd : k ≤ d := by rw [hN] at hk; exact (Nat.pow_le_pow_iff_right (by omega)).mp hk
  have hdiv : posN / 2 ^ k * 2 ^ k = posN := by rw [hN]; exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hkd)
  have := Nat.mul_le_mul_left (2 ^ k) (show b + 1 ≤ posN / 2 ^ k by omega)
  rwa [Nat.mul_comm (2 ^ k) (posN / 2 ^ k), hdiv] at this

/-! ## Position columns -/

/-- **Lane `j` of a position column** is `F` of record `2^k·b + j`. -/
theorem lane_posCol {F : ℕ → ℕ} {k b : ℕ} (hb : 2 ^ k * (b + 1) ≤ posN) :
    posCol F k b < 2 ^ (64 * 2 ^ k) ∧ ∀ j < 2 ^ k, lane (posCol F k b) 64 j = F (record (2 ^ k * b + j)) % 2 ^ 64 := by
  obtain ⟨-, -, hc, hr⟩ := sub_block hb
  obtain ⟨h1, h2⟩ := RTree.col_spec (w := 64) F k _ hc
  exact ⟨h1, fun j hj ↦ by rw [posCol, h2 j hj, hr j hj]⟩

/-- **A position column in chunks**: when chunk `b` of `C` is `posCol F k b` for every chunk, lane `g`
of `C` is `F (record g)`, at every position. -/
theorem lane_cols {F : ℕ → ℕ} {k : ℕ} {C : List ℕ} (hk : 2 ^ k ≤ posN)
    (hC : ∀ b < posN / 2 ^ k, C.getD b 0 = posCol F k b) {g : ℕ} (hg : g < posN) :
    Chunks.lane C 64 (2 ^ k) g = F (record g) % 2 ^ 64 := by
  obtain ⟨d, -, -, hN⟩ := core_complete
  have hkd : k ≤ d := by
    rw [hN] at hk; exact (Nat.pow_le_pow_iff_right (by omega)).mp hk
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hdiv : posN / 2 ^ k * 2 ^ k = posN := by rw [hN]; exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hkd)
  have hb : g / 2 ^ k < posN / 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul hp, hdiv]; exact hg
  have hb' : 2 ^ k * (g / 2 ^ k + 1) ≤ posN := by
    have := Nat.mul_le_mul_left (2 ^ k) (show g / 2 ^ k + 1 ≤ posN / 2 ^ k by omega)
    rwa [Nat.mul_comm (2 ^ k) (posN / 2 ^ k), hdiv] at this
  unfold Chunks.lane
  rw [hC _ hb, (lane_posCol hb').2 _ (Nat.mod_lt _ hp), Nat.div_add_mod]

/-! ## Occurrence columns -/

/-- **An occurrence column** is the column of its block's runs, and counts them. -/
theorem occCol_spec {c : ℕ → ℕ} {G : ℕ → ℕ → ℕ} {k b : ℕ} (hb : 2 ^ k * (b + 1) ≤ posN) :
    occCol c G k b = (packL 64 (RTree.occs 64 c G (block k b)), (RTree.occs 64 c G (block k b)).length) := by
  obtain ⟨-, -, hc, hr⟩ := sub_block hb
  unfold occCol
  rw [RTree.occ_spec, RTree.leaves_eq k _ hc]
  have : (List.range (2 ^ k)).map (RTree.chunk (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b)) (2 ^ k / 2)) =
      block k b := List.map_congr_left fun j hj ↦ hr j (List.mem_range.mp hj)
  rw [this]

/-- **Lane `o` of an occurrence column** is entry `o` of its block's runs, `0` past them. -/
theorem lane_occCol {c : ℕ → ℕ} {G : ℕ → ℕ → ℕ} {k b : ℕ} (hb : 2 ^ k * (b + 1) ≤ posN) (o : ℕ) :
    lane (occCol c G k b).1 64 o = (RTree.occs 64 c G (block k b)).getD o 0 := by
  rw [occCol_spec hb]; exact lane_packL (RTree.occs_lt _) o

/-- The runs of a block are the runs of its records, at positions `2^k·b + j`. -/
theorem mem_occs {c : ℕ → ℕ} {G : ℕ → ℕ → ℕ} {k b x : ℕ} :
    x ∈ RTree.occs 64 c G (block k b) ↔ ∃ j < 2 ^ k, ∃ i < c (record (2 ^ k * b + j)),
      x = G (record (2 ^ k * b + j)) i % 2 ^ 64 := by
  simp only [RTree.occs, block, RTree.runOf, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, i, hi, rfl⟩; exact ⟨j, hj, i, hi, rfl⟩
  · rintro ⟨j, hj, i, hi, rfl⟩; exact ⟨_, ⟨j, hj, rfl⟩, i, hi, rfl⟩

/-! ## Value occurrences -/

theorem bits_lt (x o w : ℕ) : bits x o w < 2 ^ w := by
  unfold bits
  rw [show Nat.pow 2 (Nat.add o w) = 2 ^ o * 2 ^ w by rw [← pow_add]; rfl]
  exact Nat.div_lt_of_lt_mul (Nat.mod_lt _ (by positivity))

/-- **An occurrence lane's fields**, and its bound (top bit clear, for `LExp.le`). -/
theorem occLane_fields (r : ℕ) {i : ℕ} (hi : i < 2 ^ 12) :
    occLane r i % 2 ^ 20 = Rec.pos r ∧ occLane r i / 2 ^ 20 % 2 ^ 12 = i ∧
      occLane r i / 2 ^ 32 % 2 ^ 20 = Rec.val r i ∧ occLane r i / 2 ^ 52 = Rec.kind r ∧ occLane r i < 2 ^ 57 := by
  have h1 : Rec.pos r < 2 ^ 20 := bits_lt _ _ _
  have h2 : Rec.val r i < 2 ^ 20 := bits_lt _ _ _
  have h3 : Rec.kind r < 2 ^ 5 := bits_lt _ _ _
  have e : occLane r i = Rec.pos r + 1048576 * i + 4294967296 * Rec.val r i + 4503599627370496 * Rec.kind r := by
    show Rec.pos r + 1048576 * i + (4294967296 * Rec.val r i + 4503599627370496 * Rec.kind r) = _; omega
  rw [e]; norm_num at hi h1 h2 h3 ⊢
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end
end LeanVM.Guest.Image
