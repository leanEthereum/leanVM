/-
  LeanVM.Guest.Image.Fields

  The core IR's image as literal columns, read field by field: lane `g` of each position column
  is a field of `record g`, and the value occurrences' lanes are the runs of the records.
-/

module

public import LeanVM.Guest.Image.Gen.PosKind
public import LeanVM.Guest.Image.Gen.PosCtxE
public import LeanVM.Guest.Image.Gen.PosCtxT
public import LeanVM.Guest.Image.Gen.PosCtxA
public import LeanVM.Guest.Image.Gen.PosNv
public import LeanVM.Guest.Image.Gen.PosVal0
public import LeanVM.Guest.Image.Gen.PosVal1
public import LeanVM.Guest.Image.Gen.PosVal2
public import LeanVM.Guest.Image.Gen.PosVal3
public import LeanVM.Guest.Image.Gen.PosVal4
public import LeanVM.Guest.Image.Gen.PosLo
public import LeanVM.Guest.Image.Gen.PosHi
public import LeanVM.Guest.Image.Gen.Occ

/-!
# The image's columns, by field

The columns of `LeanVM.Guest.Image.Cols` as literals (`Gen/Pos*`, `Gen/Occ`, by
`scripts/image/gen.py`), tied once: a consumer imports this module and reads lanes.

**Position columns**, chunks of `posLanes = 2^18` positions, 64-bit lanes: at every position
`g < posN`, `Chunks.lane C 64 posLanes g` is

* `Gen.posKind`: `kind g`; `Gen.posCtxE`, `posCtxT`, `posCtxA`: `(ctx g).e`, `.t`, `.a`;
* `Gen.posNv`: `nv g`; `Gen.posVal0` to `posVal4`: `val g 0` to `val g 4` (past `nv g`, the
  record's bits there);
* `Gen.posLo`, `Gen.posHi`: `Rec.lo (record g)`, `Rec.hi (record g)` (a constant's limbs; the
  low 32 bits of `posLo` are also `Rec.off`, the low 12 `Rec.nIns` and `Rec.nArgs`, the low 4
  `Rec.hint`, bits 12 and 13 `Rec.inOdd` and `Rec.outOdd`).

What `kind`, `ctx`, `val` and the limbs say of the core IR is `stmt_at`'s and `fn_at`'s.

**Value occurrences**, a chunk of `occLanes = 2^18` lanes per block of `occBlock = 2^15`
positions: lane `o` of chunk `b` is entry `o` of `RTree.occs 64 Rec.nv occLane (block 15 b)`,
the runs `occLane (record g) i`, `i < nv g`, of the block's positions `g` in order, then `0`
(`lane_occ`); `Gen.occN` counts each chunk's lanes (`occN_eq`); `mem_occs` and `occLane_fields`
read an entry: the position `g`, `i`, `val g i` and `kind g`, every field below `2^57`.
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Packed

public section

/-- Positions per chunk of a position column. -/
abbrev posLanes : ℕ := 2 ^ 18

/-- Positions per block of the value occurrences. -/
abbrev occBlock : ℕ := 2 ^ 15

/-- Lanes per chunk of the value occurrences. -/
abbrev occLanes : ℕ := 2 ^ 18

theorem posLanes_le : posLanes ≤ posN := by decide

theorem occBlock_le : occBlock ≤ posN := by decide

/-- A field below `2^64` read from its column. -/
theorem lane_field {F : ℕ → ℕ} {C : List ℕ} (hC : ∀ b < posN / 2 ^ 18, C.getD b 0 = posCol F 18 b)
    (hF : ∀ r, F r < 2 ^ 64) {g : ℕ} (hg : g < posN) : Chunks.lane C 64 posLanes g = F (record g) := by
  rw [lane_cols posLanes_le hC hg, Nat.mod_eq_of_lt (hF _)]

theorem bits_lt_64 {x o w : ℕ} (hw : w ≤ 64) : bits x o w < 2 ^ 64 :=
  lt_of_lt_of_le (bits_lt x o w) (Nat.pow_le_pow_right (by omega) hw)

variable {g : ℕ}

/-- **The kind column.** -/
theorem lane_posKind (hg : g < posN) : Chunks.lane Gen.posKind 64 posLanes g = kind g :=
  lane_field Gen.posKind_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The context's `e` column.** -/
theorem lane_posCtxE (hg : g < posN) : Chunks.lane Gen.posCtxE 64 posLanes g = (ctx g).e :=
  lane_field Gen.posCtxE_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The context's `t` column.** -/
theorem lane_posCtxT (hg : g < posN) : Chunks.lane Gen.posCtxT 64 posLanes g = (ctx g).t :=
  lane_field Gen.posCtxT_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The context's `a` column.** -/
theorem lane_posCtxA (hg : g < posN) : Chunks.lane Gen.posCtxA 64 posLanes g = (ctx g).a :=
  lane_field Gen.posCtxA_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The column of the number of own values.** -/
theorem lane_posNv (hg : g < posN) : Chunks.lane Gen.posNv 64 posLanes g = nv g :=
  lane_field Gen.posNv_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The column of own value `0`.** -/
theorem lane_posVal0 (hg : g < posN) : Chunks.lane Gen.posVal0 64 posLanes g = val g 0 :=
  lane_field Gen.posVal0_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The column of own value `1`.** -/
theorem lane_posVal1 (hg : g < posN) : Chunks.lane Gen.posVal1 64 posLanes g = val g 1 :=
  lane_field Gen.posVal1_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The column of own value `2`.** -/
theorem lane_posVal2 (hg : g < posN) : Chunks.lane Gen.posVal2 64 posLanes g = val g 2 :=
  lane_field Gen.posVal2_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The column of own value `3`.** -/
theorem lane_posVal3 (hg : g < posN) : Chunks.lane Gen.posVal3 64 posLanes g = val g 3 :=
  lane_field Gen.posVal3_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The column of own value `4`.** -/
theorem lane_posVal4 (hg : g < posN) : Chunks.lane Gen.posVal4 64 posLanes g = val g 4 :=
  lane_field Gen.posVal4_eq (fun _ ↦ bits_lt_64 (by omega)) hg

/-- **The low limbs' column.** -/
theorem lane_posLo (hg : g < posN) : Chunks.lane Gen.posLo 64 posLanes g = Rec.lo (record g) :=
  lane_field Gen.posLo_eq (fun _ ↦ bits_lt_64 le_rfl) hg

/-- **The high limbs' column.** -/
theorem lane_posHi (hg : g < posN) : Chunks.lane Gen.posHi 64 posLanes g = Rec.hi (record g) :=
  lane_field Gen.posHi_eq (fun _ ↦ bits_lt_64 le_rfl) hg

/-- **Lane `o` of chunk `b` of the value occurrences** is entry `o` of block `b`'s runs. -/
theorem lane_occ {b o : ℕ} (hb : b < posN / occBlock) (ho : o < occLanes) :
    Chunks.lane Gen.occ 64 occLanes (occLanes * b + o) = (RTree.occs 64 Rec.nv occLane (block 15 b)).getD o 0 := by
  unfold Chunks.lane
  rw [Nat.mul_add_div (by decide) , Nat.div_eq_of_lt ho, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ho,
    Gen.occ_eq b hb, lane_occCol (block_le occBlock_le hb)]

/-- **Chunk `b`'s count** is the number of block `b`'s value occurrences. -/
theorem occN_eq {b : ℕ} (hb : b < posN / occBlock) :
    Gen.occN.getD b 0 = (RTree.occs 64 Rec.nv occLane (block 15 b)).length := by
  rw [Gen.occN_eq b hb, occCol_spec (block_le occBlock_le hb)]

end
end LeanVM.Guest.Image
