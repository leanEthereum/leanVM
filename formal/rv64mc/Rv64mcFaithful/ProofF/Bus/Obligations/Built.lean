/-
  Rv64mcFaithful.ProofF.Bus.Obligations.Built

  **A layout `build_layout` made, and the allocation bounds** that `VbbPLe.lean` and `TsPLe.lean` share. They feed
  E's `walkP_le`, a `BoolVerdict` and `CompleteVerdict` fact; no `Ok` or safety module imports them.

  `BuiltFor` is E's (`Walk/Stages.lean`).

  **The layout.** `builtFor_eq` opens `build_layout`'s checks: `log_memory` and every row count bounded, the bytecode's
  log length at most `34`, the tables `tables()`, the heights from the rows and the floors, the blocks
  `busBlocksRust`'s. `busBlocks_proj` gives each block's owner and coordinates from the tables alone.

  ## Main definitions

  * `heightsOf`, `ownerCoords`, `pushShape`, `pullShape`, `countShape`

  ## Main results

  * `builtFor_eq`, `builtFor_heights_le`, `builtFor_heights_length`, `busBlocks_proj`
  * `busAlignSize_le`, `busAllocP_le`, `collectP_le`, `collectP_le_four`, `sum_map_le`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Contracts.Transcript
import Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns
import Rv64mcFaithful.ProofF.Walk.Stages

namespace Rv64mc.ProofF.Bus.Obligations

open Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Walk (BuiltFor)

/-! ## The layout's checks -/

/-- The table heights `build_layout` computes from the rows. -/
def heightsOf (rows : List (BitVec 64)) : List Nat :=
  (rows.zip Model.tableLogFloorsRust).map fun (r, floor) => max (Model.log2CeilRust r) floor

/-- **`build_layout`'s checks and fields**: `log_memory ≤ 30`, a log length at most `34` (so `log_bytecode ≤ 30`),
every row at most `2^30`, the tables `tables()`, the heights `heightsOf rows`, the blocks `busBlocksRust`'s. -/
theorem builtFor_eq {n : Nat} {l : Model.LayoutRust} (h : BuiltFor n l) :
    ∃ (rows : List (BitVec 64)) (lg : Nat), rows.length = 6 ∧ l.logMemory ≤ 30 ∧ l.logBytecode = lg - 4 ∧
      lg ≤ 34 ∧ (∀ r ∈ rows, r.toNat ≤ 2 ^ 30) ∧ l.tables = Model.tablesRust ∧ l.tableLogHeights = heightsOf rows ∧
      (l.push, l.pull, l.count) = Model.busBlocksRust Model.tablesRust (heightsOf rows) rows := by
  obtain ⟨lm, rows, hr, hb⟩ := h
  obtain ⟨lg, ps, hc, -, rfl⟩ := Layout.buildLayoutRust_open hb
  have hlm : lm ≤ 30#64 := hc.2.1
  have hrows : rows.all (fun r => r ≤ 1#64 <<< 30) := hc.2.2.1
  have hlg : lg ≤ 34 := hc.2.2.2.2
  refine ⟨rows, lg, hr, ?_, rfl, hlg, ?_, rfl, rfl, rfl⟩
  · simpa [BitVec.le_def] using hlm
  · intro r hr'
    have := List.all_eq_true.mp hrows r hr'
    simp only [decide_eq_true_eq, BitVec.le_def] at this
    simpa using this

/-- **Every height of a built layout is at most `30`**: a row count at most `2^30`, a floor at most `9`. -/
theorem builtFor_heights_le {n : Nat} {l : Model.LayoutRust} (h : BuiltFor n l) :
    ∀ x ∈ l.tableLogHeights, x ≤ 30 := by
  obtain ⟨_, _, -, hb⟩ := h
  exact Layout.buildLayoutRust_heights_le hb

/-- **A built layout has six heights.** -/
theorem builtFor_heights_length {n : Nat} {l : Model.LayoutRust} (h : BuiltFor n l) :
    l.tableLogHeights.length = 6 := by
  obtain ⟨rows, -, h6, -, -, -, -, -, hH, -⟩ := builtFor_eq h
  rw [hH, heightsOf, List.length_map, List.length_zip, h6]
  rfl

/-! ## The blocks' owners and coordinates -/

/-- A block's owner and coordinates, all that the forms' allocations read. -/
def ownerCoords (b : BusBlock) : Nat × List Form := (b.owner, b.coordinates)

/-- The push blocks' owners and coordinates: each table's push flushes. -/
def pushShape : List (Nat × List Form) :=
  Model.tablesRust.flatMap fun t => t.flushes.push.map fun c => (t.opcode, c)

/-- The pull blocks' owners and coordinates: each table's pull flushes. -/
def pullShape : List (Nat × List Form) :=
  Model.tablesRust.flatMap fun t => t.flushes.pull.map fun c => (t.opcode, c)

/-- The count blocks' owners and coordinates: each table's count columns. -/
def countShape : List (Nat × List Form) :=
  Model.tablesRust.flatMap fun t => t.countColumns.map fun l => (t.opcode, [Model.colRust l 0])

private theorem blocks_proj (ts : List Model.TableRust) : ∀ (hs : List Nat) (rs : List (BitVec 64))
    (a b c : List BusBlock), ts.length ≤ hs.length → ts.length ≤ rs.length →
    let r := ((ts.zip hs).zip rs).foldl (fun acc ((table, height), rows) =>
      let block := fun (coordinates : List Form) =>
        ({ logRows := height, rows := rows.toNat, coordinates, owner := table.opcode } : BusBlock)
      (acc.1 ++ table.flushes.push.map block, acc.2.1 ++ table.flushes.pull.map block,
        acc.2.2 ++ table.countColumns.map fun l => block [Model.colRust l 0])) (a, b, c)
    r.1.map ownerCoords = a.map ownerCoords ++ ts.flatMap (fun t => t.flushes.push.map fun c => (t.opcode, c)) ∧
      r.2.1.map ownerCoords = b.map ownerCoords ++ ts.flatMap (fun t => t.flushes.pull.map fun c => (t.opcode, c)) ∧
      r.2.2.map ownerCoords = c.map ownerCoords ++
        ts.flatMap (fun t => t.countColumns.map fun l => (t.opcode, [Model.colRust l 0])) := by
  induction ts with
  | nil => intro hs rs a b c _ _; simp
  | cons t ts ih =>
    intro hs rs a b c h1 h2
    cases hs with
    | nil => simp at h1
    | cons hd hs =>
    cases rs with
    | nil => simp at h2
    | cons rd rs =>
    simp only [List.length_cons, Nat.add_le_add_iff_right] at h1 h2
    simp only [List.zip_cons_cons, List.foldl_cons] at *
    obtain ⟨e1, e2, e3⟩ := ih hs rs _ _ _ h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rw [e1]; simp [ownerCoords, Function.comp_def]
    · rw [e2]; simp [ownerCoords, Function.comp_def]
    · rw [e3]; simp [ownerCoords, Function.comp_def]

/-- **The blocks' owners and coordinates come from the tables alone**, for six heights and six rows. -/
theorem busBlocks_proj {hs : List Nat} {rs : List (BitVec 64)} (h1 : hs.length = 6) (h2 : rs.length = 6) :
    (Model.busBlocksRust Model.tablesRust hs rs).1.map ownerCoords = pushShape ∧
      (Model.busBlocksRust Model.tablesRust hs rs).2.1.map ownerCoords = pullShape ∧
      (Model.busBlocksRust Model.tablesRust hs rs).2.2.map ownerCoords = countShape := by
  have := blocks_proj Model.tablesRust hs rs [] [] [] (by rw [h1]; rfl) (by rw [h2]; rfl)
  simp only [List.map_nil, List.nil_append] at this
  exact this

/-! ## Allocations -/

/-- An `alignSize` charge is at most `24` bytes over the size. -/
theorem busAlignSize_le (x : Nat) : alignSize x ≤ x + 24 := by
  unfold alignSize alignUp minSize; omega

/-- An `allocP` charge is at most `24` bytes over the size. -/
theorem busAllocP_le (x : Nat) : allocP x ≤ x + 24 := by
  unfold allocP alignSize alignUp minSize; split <;> omega

private theorem collectCaps_sublist {n m : Nat} (h : n ≤ m) : (collectCaps n).Sublist (collectCaps m) := by
  unfold collectCaps
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, show m ≠ 0 by omega, ↓reduceIte]
    exact (List.monotone_filter_right _ fun j hj => by
      simp only [decide_eq_true_eq] at hj ⊢; exact hj.imp_right fun h' => lt_of_lt_of_le h' h).map _

private theorem collectP_mono {n m : Nat} (h : n ≤ m) : collectP n ≤ collectP m :=
  ((collectCaps_sublist h).map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- A collected `Vec<E>` of at most 128 scalars: the capacities 4 to 128. -/
theorem collectP_le {n : Nat} (h : n ≤ 128) : collectP n ≤ 4032 :=
  (collectP_mono h).trans (by decide +kernel)

/-- A collected `Vec<E>` of at most 4 scalars: the capacity 4. -/
theorem collectP_le_four {n : Nat} (h : n ≤ 4) : collectP n ≤ 64 :=
  (collectP_mono h).trans (by decide +kernel)

/-- A sum of `l.length` terms, each at most `B`. -/
theorem sum_map_le {α : Type} (l : List α) (f : α → Nat) (B : Nat) (h : ∀ x ∈ l, f x ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    rw [Nat.succ_mul]; omega

end Rv64mc.ProofF.Bus.Obligations
