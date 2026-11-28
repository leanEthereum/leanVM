/-
  LeanVM.Guest.Image.Fields

  The core IR's image as literal columns, read field by field: lane `g` of each position column
  is a field of `record g`, and the value occurrences' lanes are the runs of the records.
-/

module

public import LeanVM.Guest.Image.Gen.Pos
public import LeanVM.Guest.Image.Gen.OccD

/-!
# The image's columns, by field

The columns of `LeanVM.Guest.Image.Cols` as literals (`Gen/Pos*`, `Gen/OccD*`, by
`scripts/image/gen.py`), tied once: a consumer imports this module and reads lanes.

**Packed position columns**, chunks of `posLanes = 2^18` positions, 64-bit lanes: at every position
`g < posN`, `Chunks.lane C 64 posLanes g` is

* `Gen.posKindNv`: `kind g + 2^5·nv g` (`lane_posKindNv`, read back by `kindNv_fields`);
* `Gen.posCtx`: `e + 2^20·t + 2^40·a` of `ctx g` (`lane_posCtx`, `ctx_fields`);
* `Gen.posVal012`: `val g 0 + 2^20·val g 1 + 2^40·val g 2`, `Gen.posVal34`: `val g 3 + 2^20·val g 4`
  (`lane_posVal012`, `lane_posVal34`, `vals_fields`; past `nv g`, the record's bits there);
* `Gen.posLo`, `Gen.posHi`: `Rec.lo (record g)`, `Rec.hi (record g)` (a constant's limbs; the
  low 32 bits of `posLo` are also `Rec.off`, the low 12 `Rec.nIns` and `Rec.nArgs`, the low 4
  `Rec.hint`, bits 12 and 13 `Rec.inOdd` and `Rec.outOdd`).

Each field's own column (`Gen.posKind`, `posNv`, `posCtxE`, `posCtxT`, `posCtxA`, `posVal0` to
`posVal4`) is computed from its packed column by whole-column operations (`fldCol`), with its
theorem (`lane_posKind`, …). What `kind`, `ctx`, `val` and the limbs say of the core IR is
`stmt_at`'s and `fn_at`'s.

**Dense value occurrences**: chunk `c < Gen.occDN.length` of `Gen.occD`, `occLanes = 2^18` lanes,
holds the runs `occLane (record g) i`, `i < nv g`, of the positions `g` of its blocks of `2^12`
positions, `Gen.occDBlk[c]` to `Gen.occDBlk[c+1]`, in order, then `0` (`lane_occD`); `Gen.occDN`
counts them (`occDN_eq`); the blocks run from `0` to the image's end (`occDBlk_ok`). `mem_occs` and
`occLane_fields` read an entry: the position `g`, `i`, `val g i` and `kind g`, every field below
`2^57`.

The block-aligned occurrence chunks of before (`Gen.occ`, a chunk per block of `occBlock = 2^15`
positions, `lane_occ`, `occN_eq`) are kept, computed rather than literal: read the dense ones.
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Packed

@[expose] public section

/-- Positions per chunk of a position column. -/
abbrev posLanes : ℕ := 2 ^ 18

/-- Positions per block of the value occurrences. -/
abbrev occBlock : ℕ := 2 ^ 15

/-- Lanes per chunk of the value occurrences. -/
abbrev occLanes : ℕ := 2 ^ 18

theorem posLanes_le : posLanes ≤ posN := by decide

theorem occBlock_le : occBlock ≤ posN := by decide

namespace Gen

/-- The kind and number of own values' column, `kind + 2^5·nv`. -/
noncomputable def posKindNv : List ℕ := posChunks.map (·.getD 0 0)

/-- The context's column, `e + 2^20·t + 2^40·a`. -/
noncomputable def posCtx : List ℕ := posChunks.map (·.getD 1 0)

/-- The column of own values 0 to 2, `v₀ + 2^20·v₁ + 2^40·v₂`. -/
noncomputable def posVal012 : List ℕ := posChunks.map (·.getD 2 0)

/-- The column of own values 3 and 4, `v₃ + 2^20·v₄`. -/
noncomputable def posVal34 : List ℕ := posChunks.map (·.getD 3 0)

/-- The low limbs' column. -/
noncomputable def posLo : List ℕ := posChunks.map (·.getD 4 0)

/-- The high limbs' column. -/
noncomputable def posHi : List ℕ := posChunks.map (·.getD 5 0)

/-- The kind column. -/
noncomputable def posKind : List ℕ := posKindNv.map (fldCol 262144 · 0 5)

/-- The column of the number of own values. -/
noncomputable def posNv : List ℕ := posKindNv.map (fldCol 262144 · 5 12)

/-- The context's `e` column. -/
noncomputable def posCtxE : List ℕ := posCtx.map (fldCol 262144 · 0 20)

/-- The context's `t` column. -/
noncomputable def posCtxT : List ℕ := posCtx.map (fldCol 262144 · 20 20)

/-- The context's `a` column. -/
noncomputable def posCtxA : List ℕ := posCtx.map (fldCol 262144 · 40 20)

/-- The column of own value `0`. -/
noncomputable def posVal0 : List ℕ := posVal012.map (fldCol 262144 · 0 20)

/-- The column of own value `1`. -/
noncomputable def posVal1 : List ℕ := posVal012.map (fldCol 262144 · 20 20)

/-- The column of own value `2`. -/
noncomputable def posVal2 : List ℕ := posVal012.map (fldCol 262144 · 40 20)

/-- The column of own value `3`. -/
noncomputable def posVal3 : List ℕ := posVal34.map (fldCol 262144 · 0 20)

/-- The column of own value `4`. -/
noncomputable def posVal4 : List ℕ := posVal34.map (fldCol 262144 · 20 20)

/-- The value occurrences, a chunk of `2^18` lanes per block of `2^15` positions (computed: read `occD`). -/
noncomputable def occ : List ℕ := (List.range (posN / 2 ^ 15)).map fun b ↦ (occCol Rec.nv occLane 15 b).1

/-- Each block's number of occurrences (computed: read `occDN`). -/
noncomputable def occN : List ℕ := (List.range (posN / 2 ^ 15)).map fun b ↦ (occCol Rec.nv occLane 15 b).2

theorem occ_eq : ∀ b < posN / 2 ^ 15, occ.getD b 0 = (occCol Rec.nv occLane 15 b).1 := fun b hb ↦ by
  rw [occ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]; rfl

theorem occN_eq : ∀ b < posN / 2 ^ 15, occN.getD b 0 = (occCol Rec.nv occLane 15 b).2 := fun b hb ↦ by
  rw [occN, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hb]; rfl

end Gen

/-! ## Reading chunks -/

theorem getD_map_zero {α : Type} {f : α → ℕ} {d : α} (hf : f d = 0) (L : List α) (i : ℕ) :
    (L.map f).getD i 0 = f (L.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> simp [hf]

theorem fldCol_zero (n o m : ℕ) : fldCol n 0 o m = 0 := by
  show (0 >>> o) &&& _ = 0; rw [Nat.zero_shiftRight, Nat.zero_and]

/-- Chunk `b` of a packed position column is entry `i` of `posChunk b`. -/
theorem packed_getD (i : ℕ) {b : ℕ} (hb : b < posN / 2 ^ 18) :
    (Gen.posChunks.map (·.getD i 0)).getD b 0 = (posChunk b).getD i 0 := by
  rw [getD_map_zero (d := []) rfl, Gen.posChunks_eq b hb]

/-- A column in chunks, each chunk's lanes a function of the positions. -/
theorem lane_chunks {C : List ℕ} {Col F : ℕ → ℕ} (hC : ∀ b < posN / 2 ^ 18, C.getD b 0 = Col b)
    (hF : ∀ b j, 2 ^ 18 * (b + 1) ≤ posN → j < 2 ^ 18 → lane (Col b) 64 j = F (2 ^ 18 * b + j)) {g : ℕ} (hg : g < posN) :
    Chunks.lane C 64 posLanes g = F g := by
  obtain ⟨d, -, -, hN⟩ := core_complete
  have hkd : 18 ≤ d := by
    have := posLanes_le; rw [hN] at this; exact (Nat.pow_le_pow_iff_right (by omega)).mp this
  have hdiv : posN / 2 ^ 18 * 2 ^ 18 = posN := by rw [hN]; exact Nat.div_mul_cancel (Nat.pow_dvd_pow 2 hkd)
  have hb : g / 2 ^ 18 < posN / 2 ^ 18 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), hdiv]; exact hg
  unfold Chunks.lane
  rw [hC _ hb, hF _ _ (block_le posLanes_le hb) (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.div_add_mod]

variable {g : ℕ}

/-- **The kind and number of own values' column.** -/
theorem lane_posKindNv (hg : g < posN) : Chunks.lane Gen.posKindNv 64 posLanes g = kind g + 2 ^ 5 * nv g :=
  lane_chunks (Col := kindNvCol) (F := fun g ↦ kind g + 2 ^ 5 * nv g) (fun _ hb ↦ packed_getD 0 hb) (fun _ _ hb hj ↦ lane_kindNvCol hb hj) hg

/-- **The context's column.** -/
theorem lane_posCtx (hg : g < posN) :
    Chunks.lane Gen.posCtx 64 posLanes g = (ctx g).e + 2 ^ 20 * (ctx g).t + 2 ^ 40 * (ctx g).a :=
  lane_chunks (Col := ctxCol) (F := fun g ↦ (ctx g).e + 2 ^ 20 * (ctx g).t + 2 ^ 40 * (ctx g).a) (fun _ hb ↦ packed_getD 1 hb) (fun _ _ hb hj ↦ lane_ctxCol hb hj) hg

/-- **The column of own values 0 to 2.** -/
theorem lane_posVal012 (hg : g < posN) :
    Chunks.lane Gen.posVal012 64 posLanes g = val g 0 + 2 ^ 20 * val g 1 + 2 ^ 40 * val g 2 :=
  lane_chunks (Col := val012Col) (F := fun g ↦ val g 0 + 2 ^ 20 * val g 1 + 2 ^ 40 * val g 2) (fun _ hb ↦ packed_getD 2 hb) (fun _ _ hb hj ↦ lane_val012Col hb hj) hg

/-- **The column of own values 3 and 4.** -/
theorem lane_posVal34 (hg : g < posN) : Chunks.lane Gen.posVal34 64 posLanes g = val g 3 + 2 ^ 20 * val g 4 :=
  lane_chunks (Col := val34Col) (F := fun g ↦ val g 3 + 2 ^ 20 * val g 4) (fun _ hb ↦ packed_getD 3 hb) (fun _ _ hb hj ↦ lane_val34Col hb hj) hg

/-- **The low limbs' column.** -/
theorem lane_posLo (hg : g < posN) : Chunks.lane Gen.posLo 64 posLanes g = Rec.lo (record g) :=
  lane_chunks (Col := (posRaw 14 4 4 ·)) (F := fun g ↦ Rec.lo (record g)) (fun _ hb ↦ by rw [Gen.posLo, packed_getD 4 hb]; simp only [posChunk, List.getD_cons_succ, List.getD_cons_zero]) (fun _ _ hb hj ↦ lane_loCol hb hj) hg

/-- **The high limbs' column.** -/
theorem lane_posHi (hg : g < posN) : Chunks.lane Gen.posHi 64 posLanes g = Rec.hi (record g) :=
  lane_chunks (Col := (posRaw 14 4 5 ·)) (F := fun g ↦ Rec.hi (record g)) (fun _ hb ↦ by rw [Gen.posHi, packed_getD 5 hb]; simp only [posChunk, List.getD_cons_succ, List.getD_cons_zero]) (fun _ _ hb hj ↦ lane_hiCol hb hj) hg

/-! ## Reading packed lanes -/

theorem pack_mod {a b m : ℕ} (ha : a < 2 ^ m) : (a + 2 ^ m * b) % 2 ^ m = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem pack_div {a b m : ℕ} (ha : a < 2 ^ m) : (a + 2 ^ m * b) / 2 ^ m = b := by
  rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- **The kind and the number of own values**, read back: the low 5 bits and the rest, below `2^17`. -/
theorem kindNv_fields (g : ℕ) : (kind g + 2 ^ 5 * nv g) % 2 ^ 5 = kind g ∧ (kind g + 2 ^ 5 * nv g) / 2 ^ 5 = nv g ∧
    kind g + 2 ^ 5 * nv g < 2 ^ 17 := by
  have h1 : kind g < 2 ^ 5 := bits_lt _ _ _
  have h2 : nv g < 2 ^ 12 := bits_lt _ _ _
  exact ⟨pack_mod h1, pack_div h1, by omega⟩

/-- Three 20-bit fields `x + 2^20·y + 2^40·z`, read back, below `2^60`. -/
theorem fields3 {x y z : ℕ} (hx : x < 2 ^ 20) (hy : y < 2 ^ 20) (hz : z < 2 ^ 20) :
    (x + 2 ^ 20 * y + 2 ^ 40 * z) % 2 ^ 20 = x ∧ (x + 2 ^ 20 * y + 2 ^ 40 * z) / 2 ^ 20 % 2 ^ 20 = y ∧
      (x + 2 ^ 20 * y + 2 ^ 40 * z) / 2 ^ 40 = z ∧ x + 2 ^ 20 * y + 2 ^ 40 * z < 2 ^ 60 := by
  omega

/-- **The context**, read back from its packed lane. -/
theorem ctx_fields (g : ℕ) :
    ((ctx g).e + 2 ^ 20 * (ctx g).t + 2 ^ 40 * (ctx g).a) % 2 ^ 20 = (ctx g).e ∧
      ((ctx g).e + 2 ^ 20 * (ctx g).t + 2 ^ 40 * (ctx g).a) / 2 ^ 20 % 2 ^ 20 = (ctx g).t ∧
      ((ctx g).e + 2 ^ 20 * (ctx g).t + 2 ^ 40 * (ctx g).a) / 2 ^ 40 = (ctx g).a ∧
      (ctx g).e + 2 ^ 20 * (ctx g).t + 2 ^ 40 * (ctx g).a < 2 ^ 60 :=
  fields3 (bits_lt _ _ _) (bits_lt _ _ _) (bits_lt _ _ _)

/-- **Own values 0 to 2**, read back from their packed lane. -/
theorem val012_fields (g : ℕ) :
    (val g 0 + 2 ^ 20 * val g 1 + 2 ^ 40 * val g 2) % 2 ^ 20 = val g 0 ∧
      (val g 0 + 2 ^ 20 * val g 1 + 2 ^ 40 * val g 2) / 2 ^ 20 % 2 ^ 20 = val g 1 ∧
      (val g 0 + 2 ^ 20 * val g 1 + 2 ^ 40 * val g 2) / 2 ^ 40 = val g 2 ∧
      val g 0 + 2 ^ 20 * val g 1 + 2 ^ 40 * val g 2 < 2 ^ 60 :=
  fields3 (bits_lt _ _ _) (bits_lt _ _ _) (bits_lt _ _ _)

/-- **Own values 3 and 4**, read back from their packed lane. -/
theorem val34_fields (g : ℕ) :
    (val g 3 + 2 ^ 20 * val g 4) % 2 ^ 20 = val g 3 ∧ (val g 3 + 2 ^ 20 * val g 4) / 2 ^ 20 = val g 4 ∧
      val g 3 + 2 ^ 20 * val g 4 < 2 ^ 40 := by
  have h1 : val g 3 < 2 ^ 20 := bits_lt _ _ _
  have h2 : val g 4 < 2 ^ 20 := bits_lt _ _ _
  exact ⟨pack_mod h1, pack_div h1, by omega⟩

/-! ## Each field's column -/

/-- A field of a packed column, by whole-column operations. -/
theorem lane_fldCols {C : List ℕ} {o m : ℕ} (h : o + m ≤ 64) (g : ℕ) :
    Chunks.lane (C.map (fldCol 262144 · o m)) 64 posLanes g = Chunks.lane C 64 posLanes g / 2 ^ o % 2 ^ m := by
  unfold Chunks.lane
  rw [getD_map_zero (f := fun x ↦ fldCol 262144 x o m) (d := 0) (fldCol_zero _ _ _), lane_fldCol h (lt_of_lt_of_eq (Nat.mod_lt g (Nat.two_pow_pos 18)) (by norm_num))]

/-- **The kind column.** -/
theorem lane_posKind (hg : g < posN) : Chunks.lane Gen.posKind 64 posLanes g = kind g := by
  rw [Gen.posKind, lane_fldCols (by norm_num), lane_posKindNv hg, pow_zero, Nat.div_one, (kindNv_fields g).1]

/-- **The column of the number of own values.** -/
theorem lane_posNv (hg : g < posN) : Chunks.lane Gen.posNv 64 posLanes g = nv g := by
  rw [Gen.posNv, lane_fldCols (by norm_num), lane_posKindNv hg, (kindNv_fields g).2.1,
    Nat.mod_eq_of_lt (show nv g < 2 ^ 12 from bits_lt _ _ _)]

/-- **The context's `e` column.** -/
theorem lane_posCtxE (hg : g < posN) : Chunks.lane Gen.posCtxE 64 posLanes g = (ctx g).e := by
  rw [Gen.posCtxE, lane_fldCols (by norm_num), lane_posCtx hg, pow_zero, Nat.div_one, (ctx_fields g).1]

/-- **The context's `t` column.** -/
theorem lane_posCtxT (hg : g < posN) : Chunks.lane Gen.posCtxT 64 posLanes g = (ctx g).t := by
  rw [Gen.posCtxT, lane_fldCols (by norm_num), lane_posCtx hg, (ctx_fields g).2.1]

/-- **The context's `a` column.** -/
theorem lane_posCtxA (hg : g < posN) : Chunks.lane Gen.posCtxA 64 posLanes g = (ctx g).a := by
  rw [Gen.posCtxA, lane_fldCols (by norm_num), lane_posCtx hg, (ctx_fields g).2.2.1,
    Nat.mod_eq_of_lt (show (ctx g).a < 2 ^ 20 from bits_lt _ _ _)]

/-- **The column of own value `0`.** -/
theorem lane_posVal0 (hg : g < posN) : Chunks.lane Gen.posVal0 64 posLanes g = val g 0 := by
  rw [Gen.posVal0, lane_fldCols (by norm_num), lane_posVal012 hg, pow_zero, Nat.div_one, (val012_fields g).1]

/-- **The column of own value `1`.** -/
theorem lane_posVal1 (hg : g < posN) : Chunks.lane Gen.posVal1 64 posLanes g = val g 1 := by
  rw [Gen.posVal1, lane_fldCols (by norm_num), lane_posVal012 hg, (val012_fields g).2.1]

/-- **The column of own value `2`.** -/
theorem lane_posVal2 (hg : g < posN) : Chunks.lane Gen.posVal2 64 posLanes g = val g 2 := by
  rw [Gen.posVal2, lane_fldCols (by norm_num), lane_posVal012 hg, (val012_fields g).2.2.1,
    Nat.mod_eq_of_lt (show val g 2 < 2 ^ 20 from bits_lt _ _ _)]

/-- **The column of own value `3`.** -/
theorem lane_posVal3 (hg : g < posN) : Chunks.lane Gen.posVal3 64 posLanes g = val g 3 := by
  rw [Gen.posVal3, lane_fldCols (by norm_num), lane_posVal34 hg, pow_zero, Nat.div_one, (val34_fields g).1]

/-- **The column of own value `4`.** -/
theorem lane_posVal4 (hg : g < posN) : Chunks.lane Gen.posVal4 64 posLanes g = val g 4 := by
  rw [Gen.posVal4, lane_fldCols (by norm_num), lane_posVal34 hg, (val34_fields g).2.1,
    Nat.mod_eq_of_lt (show val g 4 < 2 ^ 20 from bits_lt _ _ _)]

/-! ## The columns as `posCol`s -/

/-- A column whose lanes are `F` of the records is, chunk by chunk, `F`'s `posCol`. -/
theorem eq_posCol {C : List ℕ} {F : ℕ → ℕ} (hF : ∀ r, F r < 2 ^ 64)
    (hlt : ∀ b < posN / 2 ^ 18, C.getD b 0 < 2 ^ (64 * 2 ^ 18))
    (hl : ∀ g < posN, Chunks.lane C 64 posLanes g = F (record g)) :
    ∀ b < posN / 2 ^ 18, C.getD b 0 = posCol F 18 b := by
  intro b hb
  have hb' := block_le posLanes_le hb
  obtain ⟨p1, p2⟩ := lane_posCol (F := F) hb'
  rw [lane_ext (hlt b hb) p1]
  intro j hj
  have hg : 2 ^ 18 * b + j < posN := lt_of_lt_of_le (by omega) hb'
  have := hl _ hg
  unfold Chunks.lane at this
  rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj] at this
  rw [this, p2 j hj, Nat.mod_eq_of_lt (hF _)]

theorem fldCols_lt (C : List ℕ) (o : ℕ) {m : ℕ} (hm : m ≤ 64) (b : ℕ) :
    (C.map (fldCol 262144 · o m)).getD b 0 < 2 ^ (64 * 2 ^ 18) := by
  rw [getD_map_zero (f := fun x ↦ fldCol 262144 x o m) (d := 0) (fldCol_zero _ _ _)]
  have := fldCol_bound 262144 (C.getD b 0) o hm
  rwa [show (262144 : ℕ) = 2 ^ 18 by norm_num] at this

theorem bits_lt_64 {x o w : ℕ} (hw : w ≤ 64) : bits x o w < 2 ^ 64 :=
  lt_of_lt_of_le (bits_lt x o w) (Nat.pow_le_pow_right (by omega) hw)


/-- A field below `2^64` read from its column. -/
theorem lane_field {F : ℕ → ℕ} {C : List ℕ} (hC : ∀ b < posN / 2 ^ 18, C.getD b 0 = posCol F 18 b)
    (hF : ∀ r, F r < 2 ^ 64) {g : ℕ} (hg : g < posN) : Chunks.lane C 64 posLanes g = F (record g) := by
  rw [lane_cols posLanes_le hC hg, Nat.mod_eq_of_lt (hF _)]

namespace Gen

theorem posKind_eq : ∀ b < posN / 2 ^ 18, posKind.getD b 0 = posCol Rec.kind 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posKind hg

theorem posNv_eq : ∀ b < posN / 2 ^ 18, posNv.getD b 0 = posCol Rec.nv 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posNv hg

theorem posCtxE_eq : ∀ b < posN / 2 ^ 18, posCtxE.getD b 0 = posCol (fun r ↦ (Rec.ctx r).e) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posCtxE hg

theorem posCtxT_eq : ∀ b < posN / 2 ^ 18, posCtxT.getD b 0 = posCol (fun r ↦ (Rec.ctx r).t) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posCtxT hg

theorem posCtxA_eq : ∀ b < posN / 2 ^ 18, posCtxA.getD b 0 = posCol (fun r ↦ (Rec.ctx r).a) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posCtxA hg

theorem posVal0_eq : ∀ b < posN / 2 ^ 18, posVal0.getD b 0 = posCol (fun r ↦ Rec.val r 0) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posVal0 hg

theorem posVal1_eq : ∀ b < posN / 2 ^ 18, posVal1.getD b 0 = posCol (fun r ↦ Rec.val r 1) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posVal1 hg

theorem posVal2_eq : ∀ b < posN / 2 ^ 18, posVal2.getD b 0 = posCol (fun r ↦ Rec.val r 2) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posVal2 hg

theorem posVal3_eq : ∀ b < posN / 2 ^ 18, posVal3.getD b 0 = posCol (fun r ↦ Rec.val r 3) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posVal3 hg

theorem posVal4_eq : ∀ b < posN / 2 ^ 18, posVal4.getD b 0 = posCol (fun r ↦ Rec.val r 4) 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 (by omega)) (fun b _ ↦ fldCols_lt _ _ (by omega) b) fun _ hg ↦ lane_posVal4 hg

theorem posLo_eq : ∀ b < posN / 2 ^ 18, posLo.getD b 0 = posCol Rec.lo 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 le_rfl) (fun b hb ↦ by rw [posLo, packed_getD 4 hb]; simp only [posChunk, List.getD_cons_succ, List.getD_cons_zero]; exact posRaw_lt b 4)
    fun _ hg ↦ lane_posLo hg

theorem posHi_eq : ∀ b < posN / 2 ^ 18, posHi.getD b 0 = posCol Rec.hi 18 b :=
  eq_posCol (fun _ ↦ bits_lt_64 le_rfl) (fun b hb ↦ by rw [posHi, packed_getD 5 hb]; simp only [posChunk, List.getD_cons_succ, List.getD_cons_zero]; exact posRaw_lt b 5)
    fun _ hg ↦ lane_posHi hg

end Gen

/-! ## Value occurrences -/

/-- **Lane `o` of chunk `b` of the block-aligned value occurrences** is entry `o` of block `b`'s runs. -/
theorem lane_occ {b o : ℕ} (hb : b < posN / occBlock) (ho : o < occLanes) :
    Chunks.lane Gen.occ 64 occLanes (occLanes * b + o) = (RTree.occs 64 Rec.nv occLane (block 15 b)).getD o 0 := by
  unfold Chunks.lane
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt ho, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ho,
    Gen.occ_eq b hb, lane_occCol (block_le occBlock_le hb)]

/-- **Chunk `b`'s count** is the number of block `b`'s value occurrences. -/
theorem occN_eq {b : ℕ} (hb : b < posN / occBlock) :
    Gen.occN.getD b 0 = (RTree.occs 64 Rec.nv occLane (block 15 b)).length := by
  rw [Gen.occN_eq b hb, occCol_spec (block_le occBlock_le hb)]

/-- **The dense chunks' blocks**: from the image's first block of `2^12` positions to its last, each chunk's
after the previous one's, each chunk at most `2^18` lanes. -/
theorem occDBlk_ok : Gen.occDBlk.getD 0 0 = 0 ∧ 2 ^ 12 * Gen.occDBlk.getD Gen.occDN.length 0 = posN ∧
    ∀ c < Gen.occDN.length, Gen.occDBlk.getD c 0 ≤ Gen.occDBlk.getD (c + 1) 0 ∧
      2 ^ 12 * Gen.occDBlk.getD (c + 1) 0 ≤ posN ∧ Gen.occDN.getD c 0 ≤ 2 ^ 18 := by
  decide

/-- The positions of dense chunk `c`. -/
noncomputable def occDSpan (c : ℕ) : List ℕ :=
  span (2 ^ 12 * Gen.occDBlk.getD c 0) (2 ^ 12 * (Gen.occDBlk.getD (c + 1) 0 - Gen.occDBlk.getD c 0))

theorem occD_spec {c : ℕ} (hc : c < Gen.occDN.length) :
    Gen.occDN.getD c 0 = (RTree.occs 64 Rec.nv occLane (occDSpan c)).length ∧
      Gen.occD.getD c 0 = packL 64 (RTree.occs 64 Rec.nv occLane (occDSpan c)) := by
  obtain ⟨-, -, hok⟩ := occDBlk_ok
  have h : 2 ^ 12 * (Gen.occDBlk.getD c 0 + (Gen.occDBlk.getD (c + 1) 0 - Gen.occDBlk.getD c 0)) ≤ posN := by
    rw [Nat.add_sub_cancel' (hok c hc).1]; exact (hok c hc).2.1
  have e := Gen.occD_eq c hc
  rw [occChunk_spec h, Prod.ext_iff] at e
  exact ⟨e.2.symm, e.1.symm⟩

/-- **Lane `o` of dense chunk `c` of the value occurrences** is entry `o` of its positions' runs. -/
theorem lane_occD {c o : ℕ} (hc : c < Gen.occDN.length) (ho : o < occLanes) :
    Chunks.lane Gen.occD 64 occLanes (occLanes * c + o) = (RTree.occs 64 Rec.nv occLane (occDSpan c)).getD o 0 := by
  unfold Chunks.lane
  rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt ho, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ho,
    (occD_spec hc).2, lane_packL (fun x hx ↦ lt_trans (occs_lt _ x hx) (by norm_num))]

/-- **Dense chunk `c`'s count** is the number of its positions' value occurrences. -/
theorem occDN_eq {c : ℕ} (hc : c < Gen.occDN.length) :
    Gen.occDN.getD c 0 = (RTree.occs 64 Rec.nv occLane (occDSpan c)).length := (occD_spec hc).1

end
end LeanVM.Guest.Image
