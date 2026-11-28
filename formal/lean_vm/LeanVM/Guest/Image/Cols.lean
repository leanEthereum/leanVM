/-
  LeanVM.Guest.Image.Cols

  The core IR's image as columns: a lane per position for a field of its record, and a lane per
  value occurrence.
-/

module

public import LeanVM.Guest.Image.Read
public import LeanVM.Guest.Packed.TreeCol
public import LeanVM.Guest.Packed.Chunks
public import LeanVM.Guest.Packed.Transpose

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


/-! ## Rows and packed columns -/

/-- A record's row, eight lanes of 64 bits: its bits 0 to 256 (lanes 0 to 3), then its `aux` bits 0 to
128 (lanes 4 and 5: `Rec.lo`, `Rec.hi`), by operations the kernel runs natively (`rowOf_eq`). -/
def rowOf (r : ℕ) : ℕ :=
  Nat.lor (Nat.land r (Nat.sub (Nat.pow 2 256) 1))
    (Nat.shiftLeft (Nat.land (Nat.shiftRight r (Nat.add 97 (Nat.mul 20 (Nat.land (Nat.shiftRight r 85) 4095))))
      (Nat.sub (Nat.pow 2 128) 1)) 256)

/-- The rows of block `b` of `2^k` positions, a lane of 512 bits each (`lane_posRows`). -/
noncomputable def posRows (k b : ℕ) : ℕ :=
  RTree.col 512 rowOf (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b)) (2 ^ k / 2)

/-- Column `c` of the rows of chunk `b` of `2^(k+s)` positions: each block of `2^k` rows transposed and
its column `c` taken, the blocks' in order (`lane_posRaw`). -/
noncomputable def posRaw (k s c b : ℕ) : ℕ :=
  RTree.run (64 * 2 ^ k) (fun j ↦ lane (transpose 64 k 3 (posRows k (2 ^ s * b + j))) (64 * 2 ^ k) c) (2 ^ s)

/-- Bits `[o, o + m)` of each of the first `n` lanes of 64 bits (`lane_fldCol`, `o + m ≤ 64`). -/
def fldCol (n x o m : ℕ) : ℕ := Nat.land (Nat.shiftRight x o) (rep 64 n (Nat.sub (Nat.pow 2 m) 1))

/-- Bits `[o, o + m)` of each of the first `n` lanes of 128 bits, their low halves the lanes of `A`, their
high halves those of `B` (`lane_bitsCol`, `o < 64`, `m ≤ 64`). -/
def bitsCol (n A B o m : ℕ) : ℕ :=
  Nat.lor (fldCol n A o (Nat.min m (Nat.sub 64 o))) (Nat.shiftLeft (fldCol n B 0 (Nat.sub (Nat.add o m) 64)) (Nat.sub 64 o))

/-- Chunk `b` of the kind and number of own values: `kind + 2^5·nv` (`lane_kindNvCol`). -/
noncomputable def kindNvCol (b : ℕ) : ℕ :=
  Nat.lor (bitsCol (2 ^ 18) (posRaw 14 4 0 b) (posRaw 14 4 1 b) 20 5)
    (Nat.shiftLeft (bitsCol (2 ^ 18) (posRaw 14 4 1 b) (posRaw 14 4 2 b) 21 12) 5)

/-- Chunk `b` of the context: `e + 2^20·t + 2^40·a` (`lane_ctxCol`). -/
noncomputable def ctxCol (b : ℕ) : ℕ := bitsCol (2 ^ 18) (posRaw 14 4 0 b) (posRaw 14 4 1 b) 25 60

/-- Chunk `b` of own values 0 to 2: `v₀ + 2^20·v₁ + 2^40·v₂` (`lane_val012Col`). -/
noncomputable def val012Col (b : ℕ) : ℕ := bitsCol (2 ^ 18) (posRaw 14 4 1 b) (posRaw 14 4 2 b) 33 60

/-- Chunk `b` of own values 3 and 4: `v₃ + 2^20·v₄` (`lane_val34Col`). -/
noncomputable def val34Col (b : ℕ) : ℕ := bitsCol (2 ^ 18) (posRaw 14 4 2 b) (posRaw 14 4 3 b) 29 40

/-- The packed columns of chunk `b` of `2^18` positions, in order: kind and number of own values, context,
own values 0 to 2, own values 3 and 4, the low and the high limbs (`posRaw 14 4 4 b`, `posRaw 14 4 5 b`). -/
noncomputable def posChunk (b : ℕ) : List ℕ :=
  [kindNvCol b, ctxCol b, val012Col b, val34Col b, posRaw 14 4 4 b, posRaw 14 4 5 b]

/-! ### A record's bits -/

theorem bits_eq (x o w : ℕ) : bits x o w = x / 2 ^ o % 2 ^ w := by
  show x % 2 ^ (o + w) / 2 ^ o = _
  rw [pow_add, Nat.mod_mul_right_div_self]

theorem bits_add (x o m n : ℕ) : bits x o (m + n) = bits x o m + 2 ^ m * bits x (o + m) n := by
  rw [bits_eq, bits_eq, bits_eq, pow_add, Nat.mod_mul, pow_add, Nat.div_div_eq_div_mul]

theorem bits_bits {x O o m n : ℕ} (h : o + m ≤ n) : bits (bits x O n) o m = bits x (O + o) m := by
  rw [bits_eq, bits_eq, bits_eq]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < m
  · simp [ht, show t + o < n by omega, show t + o + O = t + (O + o) by omega]
  · simp [ht]

theorem lane_bits (x c : ℕ) : lane x 64 c = bits x (64 * c) 64 := by rw [lane_eq, bits_eq]

theorem rowOf_eq (r : ℕ) : rowOf r = r % 2 ^ (64 * 4) + Rec.aux r 0 128 * 2 ^ (64 * 4) := by
  have hn : Nat.land (Nat.shiftRight r 85) 4095 = Rec.nv r := by
    show (r >>> 85) &&& (2 ^ 12 - 1) = bits r 85 12
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, bits_eq]
  have ha : Nat.land (Nat.shiftRight r (Nat.add 97 (Nat.mul 20 (Nat.land (Nat.shiftRight r 85) 4095))))
      (Nat.sub (Nat.pow 2 128) 1) = Rec.aux r 0 128 := by
    rw [hn]
    show (r >>> (97 + 20 * Rec.nv r)) &&& (2 ^ 128 - 1) = bits r (97 + 20 * Rec.nv r + 0) 128
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, bits_eq, Nat.add_zero]
  unfold rowOf
  rw [ha]
  show (r &&& (2 ^ 256 - 1)) ||| Rec.aux r 0 128 <<< 256 = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.lor_comm, Nat.mul_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))]
  ring

theorem rowOf_lt (r : ℕ) : rowOf r < 2 ^ (64 * (4 + 4)) := by
  rw [rowOf_eq]
  exact add_mul_lt (Nat.mod_lt r (Nat.two_pow_pos _))
    (lt_of_lt_of_le (bits_lt _ _ _) (Nat.pow_le_pow_right (by omega) (by omega)))

theorem lane_rowOf {r c : ℕ} (hc : c < 4) : lane (rowOf r) 64 c = bits r (64 * c) 64 := by
  rw [rowOf_eq, lane_add_mul (Nat.mod_lt _ (Nat.two_pow_pos _)), ite_eq_left hc,
    ← Nat.and_two_pow_sub_one_eq_mod, lane_all hc, lane_bits]

theorem lane_rowOf_lo (r : ℕ) : lane (rowOf r) 64 4 = Rec.lo r := by
  rw [rowOf_eq, lane_add_mul (Nat.mod_lt _ (Nat.two_pow_pos _)), ite_eq_right (by omega), lane_bits,
    show Rec.aux r 0 128 = bits r (97 + 20 * Rec.nv r) 128 from rfl, bits_bits (by omega)]
  rfl

theorem lane_rowOf_hi (r : ℕ) : lane (rowOf r) 64 5 = Rec.hi r := by
  rw [rowOf_eq, lane_add_mul (Nat.mod_lt _ (Nat.two_pow_pos _)), ite_eq_right (by omega), lane_bits,
    show Rec.aux r 0 128 = bits r (97 + 20 * Rec.nv r) 128 from rfl, bits_bits (by omega)]
  rfl

/-! ### Rows, transposed -/

theorem lane_posRows {k b : ℕ} (hb : 2 ^ k * (b + 1) ≤ posN) :
    posRows k b < 2 ^ (64 * 2 ^ (k + 3)) ∧ ∀ j < 2 ^ k, lane (posRows k b) 512 j = rowOf (record (2 ^ k * b + j)) := by
  obtain ⟨-, -, hc, hr⟩ := sub_block hb
  obtain ⟨h1, h2⟩ := RTree.col_spec (w := 512) rowOf k _ hc
  refine ⟨by rw [pow_add, show 64 * (2 ^ k * 2 ^ 3) = 512 * 2 ^ k by ring]; exact h1, fun j hj ↦ ?_⟩
  rw [posRows, h2 j hj, hr j hj, show (512 : ℕ) = 64 * (4 + 4) by norm_num]
  exact Nat.mod_eq_of_lt (rowOf_lt _)

theorem rot_ok : rotOk 14 3 (rotSwaps 14 3) = true := by decide

/-- **Lane `j` of column `c` of a chunk's rows** is lane `c` of position `2^18·b + j`'s row. -/
theorem lane_posRaw {b c j : ℕ} (hb : 2 ^ 18 * (b + 1) ≤ posN) (hc : c < 8) (hj : j < 2 ^ 18) :
    lane (posRaw 14 4 c b) 64 j = lane (rowOf (record (2 ^ 18 * b + j))) 64 c := by
  have hk : 0 < 2 ^ 14 := Nat.two_pow_pos 14
  have ht : j / 2 ^ 14 < 2 ^ 4 := by rw [Nat.div_lt_iff_lt_mul hk]; exact hj
  have hj' := Nat.mod_lt j hk
  have hblk : 2 ^ 14 * (2 ^ 4 * b + j / 2 ^ 14 + 1) ≤ posN := by
    refine le_trans ?_ hb
    have := Nat.mul_le_mul_left (2 ^ 14) (show 2 ^ 4 * b + j / 2 ^ 14 + 1 ≤ 2 ^ 4 * (b + 1) by omega)
    rw [show 2 ^ 14 * (2 ^ 4 * (b + 1)) = 2 ^ 18 * (b + 1) by ring] at this; exact this
  obtain ⟨r1, r2⟩ := lane_posRows hblk
  obtain ⟨t1, t2⟩ := lane_transpose (w := 64) rot_ok r1
  rw [← Nat.div_add_mod j (2 ^ 14), ← lane_lane _ 64 (2 ^ 14) _ _ hj', posRaw, RTree.run_eq,
    lane_packL (fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (Nat.two_pow_pos _)),
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some,
    Nat.mod_eq_of_lt (lane_lt _ _ _), lane_lane _ 64 _ _ _ hj', t2 c hc _ hj', ← lane_lane _ 64 (2 ^ 3) _ _ hc,
    show 64 * 2 ^ 3 = 512 by norm_num, r2 _ hj']
  congr 3
  rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_add, Nat.add_assoc]

theorem posRaw_lt (b c : ℕ) : posRaw 14 4 c b < 2 ^ (64 * 2 ^ 18) := by
  rw [posRaw, RTree.run_eq]
  have := packL_lt (w := 64 * 2 ^ 14) (L := (List.range (2 ^ 4)).map fun j ↦
    lane (transpose 64 14 3 (posRows 14 (2 ^ 4 * b + j))) (64 * 2 ^ 14) c % 2 ^ (64 * 2 ^ 14))
    (fun x hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx; exact Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [List.length_map, List.length_range, show 64 * 2 ^ 14 * 2 ^ 4 = 64 * 2 ^ 18 by ring] at this
  exact this

/-! ### Fields of lanes -/

theorem lane_fldCol {n x o m i : ℕ} (h : o + m ≤ 64) (hi : i < n) :
    lane (fldCol n x o m) 64 i = lane x 64 i / 2 ^ o % 2 ^ m := by
  have hm : 2 ^ m - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) one_pos) (Nat.pow_le_pow_right (by omega) (by omega))
  show lane ((x >>> o) &&& rep 64 n (2 ^ m - 1)) 64 i = _
  rw [lane_and_rep (by omega) hm hi, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq; intro t
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, testBit_lane, Nat.testBit_shiftRight]
  by_cases ht : t < m
  · simp [ht, show t < 64 by omega, show t + o < 64 by omega, show o + (64 * i + t) = 64 * i + (t + o) by omega]
  · simp [ht]

theorem fldCol_lt (n x o : ℕ) {m : ℕ} (hm : m ≤ 64) (i : ℕ) : lane (fldCol n x o m) 64 i < 2 ^ m := by
  have hm' : 2 ^ m - 1 < 2 ^ 64 :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) one_pos) (Nat.pow_le_pow_right (by omega) hm)
  show lane ((x >>> o) &&& rep 64 n (2 ^ m - 1)) 64 i < _
  rw [lane_land, lane_rep (by omega) hm']
  split_ifs
  · rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [Nat.and_zero]; exact Nat.two_pow_pos _

theorem fldCol_bound (n x o : ℕ) {m : ℕ} (hm : m ≤ 64) : fldCol n x o m < 2 ^ (64 * n) :=
  Nat.and_lt_two_pow _ (rep_lt (by omega) (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos m) one_pos)
    (Nat.pow_le_pow_right (by omega) hm)))

/-- A left shift of a column whose lanes leave room for it shifts each lane. -/
theorem lane_shl {Y s : ℕ} (hY : ∀ j, lane Y 64 j < 2 ^ (64 - s)) (hs : s ≤ 64) (i : ℕ) :
    lane (Y <<< s) 64 i = lane Y 64 i <<< s := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [testBit_lane, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, testBit_lane]
  by_cases ht : t < 64
  · by_cases hts : s ≤ t
    · simp only [ht, hts, show t - s < 64 by omega, show 64 * i + t - s = 64 * i + (t - s) by omega, decide_true,
        Bool.true_and, ge_iff_le, show s ≤ 64 * i + t by omega]
    · simp only [ht, decide_true, Bool.true_and, show ¬ t ≥ s by omega, decide_false, Bool.false_and]
      rcases i with _ | i
      · simp; omega
      · have hl := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hY i) (Nat.pow_le_pow_right (by omega)
          (show 64 - s ≤ 64 - s + t by omega)))
        rw [testBit_lane] at hl
        have e : 64 * (i + 1) + t - s = 64 * i + (64 - s + t) := by omega
        simp only [show 64 * (i + 1) + t ≥ s by omega, decide_true, Bool.true_and, e]
        simpa [show 64 - s + t < 64 by omega] using hl
  · simp only [ht, decide_false, Bool.false_and]
    by_cases hts : t ≥ s
    · have := Nat.testBit_lt_two_pow (lt_of_lt_of_le (hY i) (Nat.pow_le_pow_right (by omega) (show 64 - s ≤ t - s by omega)))
      rw [testBit_lane] at this
      simp only [hts, decide_true, Bool.true_and]
      exact this.symm
    · simp [hts]

theorem lane_bitsCol {n A B o m i : ℕ} (ho : o < 64) (hm : m ≤ 64) (hi : i < n) :
    lane (bitsCol n A B o m) 64 i = (lane A 64 i + 2 ^ 64 * lane B 64 i) / 2 ^ o % 2 ^ m := by
  show lane (fldCol n A o (min m (64 - o)) ||| fldCol n B 0 (o + m - 64) <<< (64 - o)) 64 i = _
  rw [lane_lor, lane_shl (fun j ↦ lt_of_lt_of_le (fldCol_lt n B 0 (by omega) j) (Nat.pow_le_pow_right (by omega) (by omega)))
    (by omega), lane_fldCol (by omega) hi, lane_fldCol (by omega) hi]
  have hA := lane_lt A 64 i
  apply Nat.eq_of_testBit_eq; intro t
  conv_rhs => rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm (lane A 64 i),
    Nat.testBit_two_pow_mul_add _ hA]
  rw [Nat.testBit_lor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.add_zero]
  by_cases h1 : t + o < 64
  · rw [ite_eq_left h1]
    simp only [show ¬ t ≥ 64 - o by omega, decide_false, Bool.false_and, Bool.or_false]
    by_cases htm : t < m
    · simp [htm, show t < min m (64 - o) by omega]
    · simp [htm, show ¬ t < min m (64 - o) by omega]
  · rw [ite_eq_right h1]
    simp only [show ¬ t < min m (64 - o) by omega, decide_false, Bool.false_and, Bool.false_or,
      show t ≥ 64 - o by omega, decide_true, Bool.true_and, show t - (64 - o) = t + o - 64 by omega]
    by_cases htm : t < m
    · simp [htm, show t + o - 64 < o + m - 64 by omega]
    · simp [htm, show ¬ t + o - 64 < o + m - 64 by omega]

theorem bitsCol_lt (n A B : ℕ) {o m : ℕ} (ho : o < 64) (hm : m ≤ 64) (i : ℕ) : lane (bitsCol n A B o m) 64 i < 2 ^ m := by
  by_cases hi : i < n
  · rw [lane_bitsCol ho hm hi]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · show lane (fldCol n A o (min m (64 - o)) ||| fldCol n B 0 (o + m - 64) <<< (64 - o)) 64 i < _
    rw [lane_lor, lane_shl (fun j ↦ lt_of_lt_of_le (fldCol_lt n B 0 (by omega) j) (Nat.pow_le_pow_right (by omega) (by omega)))
      (by omega)]
    have z : ∀ x o' m', m' ≤ 64 → lane (fldCol n x o' m') 64 i = 0 := fun x o' m' hm' ↦ by
      show lane ((x >>> o') &&& rep 64 n (2 ^ m' - 1)) 64 i = 0
      rw [lane_land, lane_rep (by omega) (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
        (Nat.pow_le_pow_right (by omega) hm')) i, ite_eq_right hi, Nat.and_zero]
    rw [z _ _ _ (by omega), z _ _ _ (by omega)]; simp


/-! ### The packed columns' lanes -/

theorem or_shl {x y s : ℕ} (hx : x < 2 ^ s) : x ||| y <<< s = x + 2 ^ s * y := by
  rw [Nat.shiftLeft_eq, Nat.lor_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hx, Nat.add_comm]

section
variable {b j : ℕ} (hb : 2 ^ 18 * (b + 1) ≤ posN) (hj : j < 2 ^ 18)
include hb hj

/-- Bits `[64·c + o, 64·c + o + m)` of a position's record, from two neighbouring raw columns. -/
theorem lane_rawPair {c o m : ℕ} (hc : c < 3) (ho : o < 64) (hm : m ≤ 64) :
    lane (bitsCol (2 ^ 18) (posRaw 14 4 c b) (posRaw 14 4 (c + 1) b) o m) 64 j =
      bits (record (2 ^ 18 * b + j)) (64 * c + o) m := by
  rw [lane_bitsCol ho hm hj, lane_posRaw hb (by omega) hj, lane_posRaw hb (by omega) hj, lane_rowOf (by omega),
    lane_rowOf (by omega), show 64 * (c + 1) = 64 * c + 64 by ring, ← bits_add, ← bits_eq, bits_bits (by omega)]

/-- **The kind and number of own values' column.** -/
theorem lane_kindNvCol : lane (kindNvCol b) 64 j = Rec.kind (record (2 ^ 18 * b + j)) + 2 ^ 5 * Rec.nv (record (2 ^ 18 * b + j)) := by
  show lane (bitsCol (2 ^ 18) (posRaw 14 4 0 b) (posRaw 14 4 1 b) 20 5 |||
    bitsCol (2 ^ 18) (posRaw 14 4 1 b) (posRaw 14 4 2 b) 21 12 <<< 5) 64 j = _
  rw [lane_lor, lane_shl (fun i ↦ lt_of_lt_of_le (bitsCol_lt _ _ _ (by norm_num) (by norm_num) i)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))) (by norm_num),
    lane_rawPair hb hj (c := 0) (by norm_num) (by norm_num) (by norm_num),
    lane_rawPair hb hj (c := 1) (by norm_num) (by norm_num) (by norm_num), or_shl (bits_lt _ _ _)]
  rfl

/-- **The context's column.** -/
theorem lane_ctxCol : lane (ctxCol b) 64 j = (ctx (2 ^ 18 * b + j)).e + 2 ^ 20 * (ctx (2 ^ 18 * b + j)).t +
    2 ^ 40 * (ctx (2 ^ 18 * b + j)).a := by
  rw [ctxCol, lane_rawPair hb hj (c := 0) (by norm_num) (by norm_num) (by norm_num),
    show 64 * 0 + 25 = 25 by rfl, show (60 : ℕ) = 20 + (20 + 20) by rfl, bits_add, bits_add]
  show _ = bits _ 25 20 + 2 ^ 20 * bits _ 45 20 + 2 ^ 40 * bits _ 65 20
  ring

/-- **The column of own values 0 to 2.** -/
theorem lane_val012Col : lane (val012Col b) 64 j = val (2 ^ 18 * b + j) 0 + 2 ^ 20 * val (2 ^ 18 * b + j) 1 +
    2 ^ 40 * val (2 ^ 18 * b + j) 2 := by
  rw [val012Col, lane_rawPair hb hj (c := 1) (by norm_num) (by norm_num) (by norm_num),
    show 64 * 1 + 33 = 97 by rfl, show (60 : ℕ) = 20 + (20 + 20) by rfl, bits_add, bits_add]
  show _ = bits _ 97 20 + 2 ^ 20 * bits _ 117 20 + 2 ^ 40 * bits _ 137 20
  ring

/-- **The column of own values 3 and 4.** -/
theorem lane_val34Col : lane (val34Col b) 64 j = val (2 ^ 18 * b + j) 3 + 2 ^ 20 * val (2 ^ 18 * b + j) 4 := by
  rw [val34Col, lane_rawPair hb hj (c := 2) (by norm_num) (by norm_num) (by norm_num),
    show 64 * 2 + 29 = 157 by rfl, show (40 : ℕ) = 20 + 20 by rfl, bits_add]
  rfl

/-- **The low limbs' column.** -/
theorem lane_loCol : lane (posRaw 14 4 4 b) 64 j = Rec.lo (record (2 ^ 18 * b + j)) := by
  rw [lane_posRaw hb (by norm_num) hj, lane_rowOf_lo]

/-- **The high limbs' column.** -/
theorem lane_hiCol : lane (posRaw 14 4 5 b) 64 j = Rec.hi (record (2 ^ 18 * b + j)) := by
  rw [lane_posRaw hb (by norm_num) hj, lane_rowOf_hi]

end

/-! ## Value occurrences, densely -/

/-- The records of positions `a` to `a + n`, in order. -/
noncomputable def span (a n : ℕ) : List ℕ := (List.range n).map fun j ↦ record (a + j)

/-- The lanes `b + 2^20·i + 2^32·((vs >>> 20·i) % 2^20)`, `i < k`, a few operations each (`occRun_eq`). -/
def occRun (k b vs : ℕ) : ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun _ _ ↦ 0)
    (fun _ ih b vs ↦ Nat.add (Nat.add b (Nat.shiftLeft (Nat.land vs 1048575) 32))
      (Nat.shiftLeft (ih (Nat.add b 1048576) (Nat.shiftRight vs 20)) 64)) k b vs

/-- Record `r`'s value occurrences' lanes (`occLane r i`, `i < nv r`) and their number (`occLeaf_eq`). -/
def occLeaf (r : ℕ) : ℕ × ℕ :=
  (occRun (Nat.land (Nat.shiftRight r 85) 4095)
      (Nat.add (Nat.land r 1048575) (Nat.shiftLeft (Nat.land (Nat.shiftRight r 20) 31) 52)) (Nat.shiftRight r 97),
    Nat.land (Nat.shiftRight r 85) 4095)

/-- The value occurrences of positions `2^k·j` to `2^k·(j + n)` and their number: a fold of each block of `2^k`
positions (`RTree.occBy`), the blocks concatenated (`occChunk_spec`). -/
noncomputable def occChunk (k j n : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ × ℕ) (0, 0) (fun s acc ↦
    (Nat.add acc.1 (Nat.shiftLeft
        (RTree.occBy 64 occLeaf (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * Nat.add j s))).1 (Nat.mul 64 acc.2)),
      Nat.add acc.2 (RTree.occBy 64 occLeaf (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * Nat.add j s))).2)) n

theorem span_add (a m n : ℕ) : span a (m + n) = span a m ++ span (a + m) n := by
  simp only [span, List.range_add, List.map_append, List.map_map, Function.comp_def, Nat.add_assoc]

theorem block_eq_span (k b : ℕ) : block k b = span (2 ^ k * b) (2 ^ k) := rfl

theorem occRun_eq : ∀ k b vs, occRun k b vs =
    packL 64 ((List.range k).map fun i ↦ b + 2 ^ 20 * i + 2 ^ 32 * (vs / 2 ^ (20 * i) % 2 ^ 20))
  | 0, _, _ => rfl
  | k + 1, b, vs => by
    have m : vs &&& 1048575 = vs % 2 ^ 20 := by
      rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    show b + (vs &&& 1048575) <<< 32 + occRun k (b + 1048576) (vs >>> 20) <<< 64 = _
    rw [occRun_eq k, m, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, List.range_succ_eq_map,
      List.map_cons, List.map_map, packL_cons]
    have hl : (List.range k).map (fun i ↦ b + 1048576 + 2 ^ 20 * i + 2 ^ 32 * (vs / 2 ^ 20 / 2 ^ (20 * i) % 2 ^ 20)) =
        (List.range k).map ((fun i ↦ b + 2 ^ 20 * i + 2 ^ 32 * (vs / 2 ^ (20 * i) % 2 ^ 20)) ∘ Nat.succ) := by
      apply List.map_congr_left; intro i _
      rw [Function.comp_apply, Nat.succ_eq_add_one, show 20 * (i + 1) = 20 + 20 * i by ring, pow_add,
        ← Nat.div_div_eq_div_mul]
      ring
    rw [hl, Nat.mul_zero, Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_zero]
    ring

theorem occLane_lt {r i : ℕ} (hi : i < Rec.nv r) : occLane r i < 2 ^ 57 :=
  (occLane_fields r (lt_trans hi (bits_lt _ _ _))).2.2.2.2

theorem occLeaf_eq (r : ℕ) : occLeaf r = (packL 64 (RTree.runOf 64 Rec.nv occLane r), (RTree.runOf 64 Rec.nv occLane r).length) := by
  have hn : r >>> 85 &&& 4095 = Rec.nv r := by
    rw [show (4095 : ℕ) = 2 ^ 12 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    exact (bits_eq _ _ _).symm
  have hB : (r &&& 1048575) + (r >>> 20 &&& 31) <<< 52 = Rec.pos r + 2 ^ 52 * Rec.kind r := by
    rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, show (31 : ℕ) = 2 ^ 5 - 1 by norm_num,
      Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    show r % 2 ^ 20 + r / 2 ^ 20 % 2 ^ 5 * 2 ^ 52 = bits r 0 20 + 2 ^ 52 * bits r 20 5
    rw [bits_eq, bits_eq, pow_zero, Nat.div_one]
    ring
  have hdef : occLeaf r = (occRun (r >>> 85 &&& 4095) ((r &&& 1048575) + (r >>> 20 &&& 31) <<< 52) (r >>> 97),
      r >>> 85 &&& 4095) := rfl
  have hl : (List.range (Rec.nv r)).map (fun i ↦ Rec.pos r + 2 ^ 52 * Rec.kind r + 2 ^ 20 * i +
      2 ^ 32 * (r >>> 97 / 2 ^ (20 * i) % 2 ^ 20)) = RTree.runOf 64 Rec.nv occLane r := by
    unfold RTree.runOf
    apply List.map_congr_left; intro i hi
    rw [List.mem_range] at hi
    rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (occLane_lt hi) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))]
    show _ = Rec.pos r + 1048576 * i + (4294967296 * bits r (97 + 20 * i) 20 + 4503599627370496 * Rec.kind r)
    rw [bits_eq, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
    ring
  rw [hdef, hn, hB, occRun_eq, hl]
  unfold RTree.runOf
  rw [List.length_map, List.length_range]

/-- **A block's value occurrences** and their number. -/
theorem occBy_block {k b : ℕ} (hb : 2 ^ k * (b + 1) ≤ posN) :
    RTree.occBy 64 occLeaf (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b)) =
      (packL 64 (RTree.occs 64 Rec.nv occLane (block k b)), (RTree.occs 64 Rec.nv occLane (block k b)).length) := by
  obtain ⟨-, -, hc, hr⟩ := sub_block hb
  rw [RTree.occBy_eq occLeaf_eq, RTree.leaves_eq k _ hc]
  have : (List.range (2 ^ k)).map (RTree.chunk (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * b)) (2 ^ k / 2)) =
      block k b := List.map_congr_left fun j hj ↦ hr j (List.mem_range.mp hj)
  rw [this]; rfl

/-- **A chunk of value occurrences**: positions `2^k·j` to `2^k·(j + n)`'s, and their number. -/
theorem occChunk_spec {k j : ℕ} : ∀ {n}, 2 ^ k * (j + n) ≤ posN →
    occChunk k j n = (packL 64 (RTree.occs 64 Rec.nv occLane (span (2 ^ k * j) (2 ^ k * n))),
      (RTree.occs 64 Rec.nv occLane (span (2 ^ k * j) (2 ^ k * n))).length)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := occChunk_spec (n := n) (le_trans (Nat.mul_le_mul_left (2 ^ k) (show j + n ≤ j + (n + 1) by omega)) h)
    have hblk : 2 ^ k * ((j + n) + 1) ≤ posN := by rwa [Nat.add_assoc]
    show ((occChunk k j n).1 + (RTree.occBy 64 occLeaf (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * (j + n)))).1 <<<
      (64 * (occChunk k j n).2), (occChunk k j n).2 +
        (RTree.occBy 64 occLeaf (RTree.sub Gen.core Gen.coreHalf (2 ^ k) (2 ^ k * (j + n)))).2) = _
    rw [ih, occBy_block hblk, Nat.shiftLeft_eq, ← packL_append, Nat.mul_succ, span_add, ← Nat.mul_add,
      ← block_eq_span]
    simp only [RTree.occs, List.flatMap_append, List.length_append]

theorem occs_lt (vs : List ℕ) : ∀ x ∈ RTree.occs 64 Rec.nv occLane vs, x < 2 ^ 63 := by
  intro x hx
  simp only [RTree.occs, RTree.runOf, List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨r, -, i, hi, rfl⟩ := hx
  have h1 := occLane_lt hi
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by norm_num)))]
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by norm_num))

end
end LeanVM.Guest.Image
