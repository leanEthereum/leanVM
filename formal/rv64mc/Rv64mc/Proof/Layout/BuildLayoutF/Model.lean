/-
  Rv64mc.Proof.Layout.BuildLayoutF.Model

  The Model's side of `build_layout` (function 45) as its functional proof walks it: the log heights `hsOf`, the
  bus blocks after `k` tables (`bpOf`, a prefix of `Model.busBlocksRust`'s fold, one table at a time by `bpOf_succ`
  through `blkStep`, the push and pull blocks first, `midOf`), the guard the entry checks (`Guard`), `log_bytecode`
  (`lbOf`), the kappas (`ksOf`) and `buildLayoutRust` past the guard (`buildLayoutRust_of`) or not (`_none`).

  ## Main definitions

  * `hsOf`, `blkOf`, `blkStep`, `bpOf`, `midOf`, `Guard`, `lbOf`, `ksOf`, `layOf`

  ## Main results

  * `hsOf_length`, `bpOf_zero`, `bpOf_succ`, `bpOf_full`, `midOf_succ`
  * `buildLayoutRust_of`, `buildLayoutRust_none`, `hsOf_le`, `ksOf_lt`
-/

import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.Layout.BuildLayoutF

open Rv64mc.Model LeanVM.Protocol.Verifier

/-- The tables' log heights: `max(log2_ceil(rows), floor)`, one per announced row up to six. -/
def hsOf (rows : List (BitVec 64)) : List ℕ :=
  (rows.zip tableLogFloorsRust).map fun (r, f) ↦ max (log2CeilRust r) f

/-- `busBlocksRust`'s `block` closure: a table's block over `coordinates`. -/
def blkOf (t : TableRust) (h : ℕ) (r : BitVec 64) (coordinates : List Form) : BusBlock :=
  { logRows := h, rows := r.toNat, coordinates, owner := t.opcode }

/-- One table's step of `busBlocksRust`'s fold. -/
def blkStep (acc : List BusBlock × List BusBlock × List BusBlock) (t : TableRust) (h : ℕ) (r : BitVec 64) :
    List BusBlock × List BusBlock × List BusBlock :=
  (acc.1 ++ t.flushes.push.map (blkOf t h r), acc.2.1 ++ t.flushes.pull.map (blkOf t h r),
    acc.2.2 ++ t.countColumns.map fun l ↦ blkOf t h r [colRust l 0])

/-- **The bus blocks after the first `k` tables.** -/
def bpOf (rows : List (BitVec 64)) (k : ℕ) : List BusBlock × List BusBlock × List BusBlock :=
  busBlocksRust (tablesRust.take k) ((hsOf rows).take k) (rows.take k)

/-- **Table `k`'s push and pull blocks added**, its count blocks not yet. -/
def midOf (rows : List (BitVec 64)) (k : ℕ) : List BusBlock × List BusBlock × List BusBlock :=
  let t := tablesRust.getD k default
  let h := (hsOf rows).getD k 0
  let r := rows.getD k 0#64
  ((bpOf rows k).1 ++ t.flushes.push.map (blkOf t h r), (bpOf rows k).2.1 ++ t.flushes.pull.map (blkOf t h r),
    (bpOf rows k).2.2)

theorem tablesRust_length : tablesRust.length = 6 := rfl

theorem hsOf_length (rows : List (BitVec 64)) : (hsOf rows).length = min rows.length 6 := by
  simp [hsOf, tableLogFloorsRust]

theorem bpOf_zero (rows : List (BitVec 64)) : bpOf rows 0 = ([], [], []) := by
  simp [bpOf, busBlocksRust]

private theorem fold_eq (l : List ((TableRust × ℕ) × BitVec 64)) (acc) :
    l.foldl (fun acc ((table, height), rows) ↦
      let block := fun (coordinates : List Form) ↦
        ({ logRows := height, rows := rows.toNat, coordinates, owner := table.opcode } : BusBlock)
      (acc.1 ++ table.flushes.push.map block, acc.2.1 ++ table.flushes.pull.map block,
        acc.2.2 ++ table.countColumns.map fun l ↦ block [colRust l 0])) acc =
      l.foldl (fun acc x ↦ blkStep acc x.1.1 x.1.2 x.2) acc := rfl

private theorem zip_take {α β : Type} (l : List α) (l' : List β) (k : ℕ) :
    (l.take k).zip (l'.take k) = (l.zip l').take k := by
  induction l generalizing l' k with
  | nil => simp
  | cons a l ih => cases l' <;> cases k <;> simp [ih]

/-- **One more table**: below the number of heights, `bpOf` grows by `blkStep` of table `k`. -/
theorem bpOf_succ (rows : List (BitVec 64)) {k : ℕ} (hk : k < (hsOf rows).length) :
    bpOf rows (k + 1) = blkStep (bpOf rows k) (tablesRust.getD k default) ((hsOf rows).getD k 0)
      (rows.getD k 0#64) := by
  have hl := hsOf_length rows
  have hr : k < rows.length := by omega
  have ht : k < tablesRust.length := by rw [tablesRust_length]; omega
  unfold bpOf busBlocksRust
  rw [fold_eq, fold_eq, zip_take, zip_take, zip_take, zip_take, List.take_add_one, List.foldl_append]
  have hz : k < ((tablesRust.zip (hsOf rows)).zip rows).length := by simp; omega
  rw [List.getElem?_eq_getElem hz]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem hr]

/-- `midOf` and the count blocks give the next `bpOf`. -/
theorem midOf_succ (rows : List (BitVec 64)) {k : ℕ} (hk : k < (hsOf rows).length) :
    bpOf rows (k + 1) = ((midOf rows k).1, (midOf rows k).2.1, (midOf rows k).2.2 ++
      (tablesRust.getD k default).countColumns.map fun l ↦
        blkOf (tablesRust.getD k default) ((hsOf rows).getD k 0) (rows.getD k 0#64) [colRust l 0]) := by
  rw [bpOf_succ rows hk]; rfl

/-- **All tables**: past the heights, `bpOf` is `busBlocksRust` of the tables, the heights and the rows. -/
theorem bpOf_full (rows : List (BitVec 64)) :
    bpOf rows (hsOf rows).length = busBlocksRust tablesRust (hsOf rows) rows := by
  have hl := hsOf_length rows
  unfold bpOf busBlocksRust
  rw [zip_take, zip_take]
  exact congrArg _ (List.take_of_length_le (by simp only [List.length_zip, tablesRust_length, hl]; omega))

/-- **The checks `build_layout` makes before it builds**: the bytecode's length a power of two whose log is in
    `[4, 34]`, `log_memory` in `[1, 30]`, every announced row at most `2^30`. -/
def Guard (len : ℕ) (lm : BitVec 64) (rows : List (BitVec 64)) : Prop :=
  ∃ ll, log2StrictRust (BitVec.ofNat 64 len) = some ll ∧ 1#64 ≤ lm ∧ lm ≤ 30#64 ∧
    (rows.all fun r ↦ r ≤ 1#64 <<< 30) = true ∧ 4 ≤ ll ∧ ll ≤ 34

/-- `log_bytecode`: the bytecode length's log, less four. -/
def lbOf (len : ℕ) : ℕ := (log2StrictRust (BitVec.ofNat 64 len)).getD 0 - 4

/-- The kappas `column_kappas` returns. -/
def ksOf (len : ℕ) (lm : BitVec 64) (rows : List (BitVec 64)) : List ℕ :=
  columnKappasRust tablesRust lm.toNat (lbOf len) (hsOf rows)

/-- The layout past the guard, with the placements `ps`. -/
def layOf (len : ℕ) (lm : BitVec 64) (rows : List (BitVec 64)) (ps : List (Option PlacementRust)) : LayoutRust :=
  ⟨lm.toNat, lbOf len, tablesRust, (busBlocksRust tablesRust (hsOf rows) rows).1,
    (busBlocksRust tablesRust (hsOf rows) rows).2.1, (busBlocksRust tablesRust (hsOf rows) rows).2.2, ps,
    (stackRust (ksOf len lm rows)).2, hsOf rows, keccakShapeOf (hsOf rows)⟩

/-- **`build_layout` past the guard**: the placements' `mapM`, each mapped to the layout. -/
theorem buildLayoutRust_of {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} (hg : Guard len lm rows) :
    buildLayoutRust len lm rows =
      ((ksOf len lm rows).zipIdx.mapM (placementRust (stackRust (ksOf len lm rows)).1)).map (layOf len lm rows) := by
  obtain ⟨ll, hl, h1, h2, h3, h4, h5⟩ := hg
  unfold buildLayoutRust
  rw [hl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · rw [Option.map_eq_bind]
    simp only [ksOf, lbOf, layOf, hsOf, hl, Option.getD_some, Function.comp_apply, Option.pure_def]
  · rename_i hc; exact absurd ⟨h1, h2, h3, h4, h5⟩ hc

/-- **`build_layout` refuses** what fails the guard. -/
theorem buildLayoutRust_none {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} (hg : ¬ Guard len lm rows) :
    buildLayoutRust len lm rows = none := by
  unfold buildLayoutRust
  cases hl : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rfl
  | some ll =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · rename_i hc; exact absurd ⟨ll, hl, hc⟩ hg
    · rfl

/-- Past the guard, every log height is at most `30`. -/
theorem hsOf_le {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} (hg : Guard len lm rows) :
    ∀ h ∈ hsOf rows, h ≤ 30 := by
  obtain ⟨-, -, -, -, h3, -, -⟩ := hg
  have hrows' : ∀ r ∈ rows.map BitVec.toNat, r ≤ 2 ^ 30 := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    have := List.all_eq_true.mp h3 x hx
    simp only [decide_eq_true_eq, BitVec.le_def] at this
    simpa using this
  have := tableLogHeights_le _ hrows'
  unfold hsOf
  rw [tableLogHeightsRust_eq]
  exact this

/-- `log_bytecode` past the guard is at most `30`. -/
theorem lbOf_le {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} (hg : Guard len lm rows) : lbOf len ≤ 30 := by
  obtain ⟨ll, hl, -, -, -, -, h5⟩ := hg
  unfold lbOf; rw [hl]; simp only [Option.getD_some]; omega

/-- **Past the guard, every kappa is below `2^64`** (`stack`'s precondition). -/
theorem ksOf_lt {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} (hg : Guard len lm rows) :
    ∀ k ∈ ksOf len lm rows, k < 2 ^ 64 := by
  have hH := hsOf_le hg
  have hB := lbOf_le hg
  have hM : lm.toNat ≤ 30 := by obtain ⟨-, -, -, h2, -⟩ := hg; rw [BitVec.le_def] at h2; simpa using h2
  have hget : ∀ i, (hsOf rows).getD i 0 ≤ 30 := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    cases h : (hsOf rows)[i]? with
    | none => simp
    | some x => exact hH x (List.mem_of_getElem? h)
  unfold ksOf columnKappasRust
  suffices ∀ (ts : List TableRust) (acc : List ℕ), (∀ k ∈ acc, k < 2 ^ 64) →
      ∀ k ∈ ts.foldl (fun kappas t ↦ kappas ++ List.replicate t.width ((hsOf rows).getD t.opcode 0)) acc,
        k < 2 ^ 64 by
    refine this _ _ ?_
    intro k hk
    simp only [keccakShapeOf, List.mem_cons, List.not_mem_nil, or_false] at hk
    have h5 := hget opKeccakRust
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · have hc : ∀ x, log2CeilRust x ≤ 64 := fun x ↦ by unfold log2CeilRust; omega
      unfold KeccakShape.slotBits
      exact lt_of_le_of_lt (Nat.add_le_add h5 (hc _)) (by norm_num)
  intro ts
  induction ts with
  | nil => exact fun acc h ↦ h
  | cons t ts ih =>
    intro acc hacc
    refine ih _ fun k hk ↦ ?_
    rcases List.mem_append.mp hk with hk | hk
    · exact hacc k hk
    · have := (List.eq_of_mem_replicate hk) ▸ hget t.opcode; omega

end Rv64mc.Proof.Layout.BuildLayoutF
