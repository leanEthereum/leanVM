/-
  Rv64mc.Proof.Layout.LayoutOkI

  `LayoutOkB.LayoutOkI` (in `LayoutOkB`'s namespace): `LayoutOk` and, as a field beside it, the bus blocks'
  coordinates reading only their owner table's columns (`FormIdxOk`, `FormIdxGlue.buildLayoutRust_idxOk`).
  `LayoutOk` cannot give the second
  (`LayoutOkModel.mem_busBlocksRust` drops the count blocks' coordinates), so it is proved where `build_layout`'s
  equation is in hand (`buildLayoutRust_okI`, beside `LayoutOkModel.buildLayoutRust_ok`) and carried with
  `LayoutOk` to `table_sumcheck`, whose forms `verify_bus_balance` builds from those coordinates. `tables_width`
  states an owner table's width as `TABLE_WIDTHS[owner]`, what `table_sumcheck`'s no-abort precondition reads.
  The third field, every table's height the `log_rows` of one of its push blocks, gives `height_le_depth`: every
  height at most the push stacking's depth, the length of the point `verify_bus_balance` passes to
  `table_sumcheck` as its equality point (that precondition's P1). The fourth, the blocks' coordinates and owners
  those of `tablesRust` (`blockShapesRust`, whatever the heights and rows), bounds what `verify_bus_balance`'s side
  loop allocates (`blockShapesRust_bounds`).

  ## Main definitions

  * `blockShape`, `blockShapes`, `blockShapesRust`, `shapeTerms`, `LayoutOkI`

  ## Main results

  * `blockShapesRust_bounds`, `buildLayoutRust_okI`, `busBlocksRust_heights`, `busBlocksRust_shapes`,
    `tablesRust_width`, `LayoutOkI.tables_width`,
    `LayoutOkI.height_le_depth`
-/

import Rv64mc.Proof.Layout.FormIdxGlue
import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.Layout.LayoutOkB

open Rv64mc.Model LeanVM.Protocol.Verifier

/-- A block's coordinates and owner, what the heights and rows leave fixed. -/
def blockShape (b : BusBlock) : List Form × ℕ := (b.coordinates, b.owner)

/-- The three sides' blocks' shapes. -/
def blockShapes (bs : List BusBlock × List BusBlock × List BusBlock) :
    List (List Form × ℕ) × List (List Form × ℕ) × List (List Form × ℕ) :=
  (bs.1.map blockShape, bs.2.1.map blockShape, bs.2.2.map blockShape)

/-- The blocks' shapes of `tablesRust`, at any heights and rows (here zero). -/
def blockShapesRust : List (List Form × ℕ) × List (List Form × ℕ) × List (List Form × ℕ) :=
  blockShapes (busBlocksRust tablesRust (List.replicate 6 0) (List.replicate 6 0#64))

/-- A block form's terms at most: the constant and each coordinate's terms. -/
def shapeTerms (s : List Form × ℕ) : ℕ := 1 + (s.1.map fun f ↦ f.terms.length).sum

/-- **The sizes `verify_bus_balance`'s side loop allocates by**, of `tablesRust`'s blocks: `51`, `51` and `45` blocks;
    at most `16` coordinates a block, `5` terms a coordinate, `2` columns a monomial; per owner and side at most
    `258` block-form terms in sum (what that side's form accumulates). -/
theorem blockShapesRust_bounds :
    blockShapesRust.1.length = 51 ∧ blockShapesRust.2.1.length = 51 ∧ blockShapesRust.2.2.length = 45 ∧
      (∀ s ∈ blockShapesRust.1 ++ blockShapesRust.2.1 ++ blockShapesRust.2.2, s.2 < 6 ∧ s.1.length ≤ 16 ∧
        ∀ f ∈ s.1, f.terms.length ≤ 5 ∧ ∀ t ∈ f.terms, t.1.length ≤ 2) ∧
      ∀ o < 6, ((blockShapesRust.1.filter (·.2 = o)).map shapeTerms).sum ≤ 258 ∧
        ((blockShapesRust.2.1.filter (·.2 = o)).map shapeTerms).sum ≤ 258 ∧
        ((blockShapesRust.2.2.filter (·.2 = o)).map shapeTerms).sum ≤ 258 := by
  decide +kernel

/-- **`LayoutOk` and the blocks' coordinates**: every coordinate of every bus block reads only its owner table's
    columns. -/
structure LayoutOkI (l : LayoutRust) : Prop where
  ok : LayoutOk l
  idx : ∀ b ∈ l.push ++ l.pull ++ l.count, ∀ c ∈ b.coordinates, FormIdxOk (l.tables.getD b.owner default).width c
  /-- Every table's height is the `log_rows` of one of its push blocks. -/
  heights : ∀ k (hk : k < l.tableLogHeights.length), ∃ b ∈ l.push, b.owner = k ∧ b.logRows = l.tableLogHeights[k]
  /-- The blocks' coordinates and owners are those of `tablesRust`'s flushes, whatever the heights and rows. -/
  shape : blockShapes (l.push, l.pull, l.count) = blockShapesRust

/-- Every table of `tablesRust` has a push flush, and the `k`-th has opcode `k`. -/
theorem tablesRust_push : ∀ k (hk : k < tablesRust.length),
    tablesRust[k].opcode = k ∧ tablesRust[k].flushes.push ≠ [] := by
  decide +kernel

/-- The step of `busBlocksRust`'s loop. -/
private def blocksStep (acc : List BusBlock × List BusBlock × List BusBlock) (x : (TableRust × ℕ) × BitVec 64) :
    List BusBlock × List BusBlock × List BusBlock :=
  let block := fun (coordinates : List Form) ↦
    ({ logRows := x.1.2, rows := x.2.toNat, coordinates, owner := x.1.1.opcode } : BusBlock)
  (acc.1 ++ x.1.1.flushes.push.map block, acc.2.1 ++ x.1.1.flushes.pull.map block,
    acc.2.2 ++ x.1.1.countColumns.map fun l ↦ block [colRust l 0])

private theorem busBlocksRust_eq (ts : List TableRust) (hs : List ℕ) (rows : List (BitVec 64)) :
    busBlocksRust ts hs rows = ((ts.zip hs).zip rows).foldl blocksStep ([], [], []) := rfl

/-- The loop over the tables keeps its push blocks and adds each table's. -/
private theorem push_fold (Z : List ((TableRust × ℕ) × BitVec 64)) :
    ∀ (acc : List BusBlock × List BusBlock × List BusBlock),
      (∀ b ∈ acc.1, b ∈ (Z.foldl blocksStep acc).1) ∧
      ∀ x ∈ Z, ∀ c ∈ x.1.1.flushes.push,
        (⟨x.1.2, x.2.toNat, c, x.1.1.opcode⟩ : BusBlock) ∈ (Z.foldl blocksStep acc).1 := by
  induction Z with
  | nil => intro acc; exact ⟨fun b hb ↦ hb, fun x hx ↦ by simp at hx⟩
  | cons z Z ih =>
    intro acc
    obtain ⟨ih1, ih2⟩ := ih (blocksStep acc z)
    refine ⟨fun b hb ↦ ih1 b (List.mem_append_left _ hb), fun x hx c hc ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ih1 _ (List.mem_append_right _ (List.mem_map_of_mem hc))
    · exact ih2 x hx c hc

/-- The loop's shapes depend only on the tables. -/
private theorem shapes_fold : ∀ (Z Z' : List ((TableRust × ℕ) × BitVec 64)), Z.map (·.1.1) = Z'.map (·.1.1) →
    ∀ acc acc', blockShapes acc = blockShapes acc' →
      blockShapes (Z.foldl blocksStep acc) = blockShapes (Z'.foldl blocksStep acc')
  | [], [], _, _, _, h => h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | z :: Z, z' :: Z', h, acc, acc', ha => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine shapes_fold Z Z' h.2 _ _ ?_
    simp only [blockShapes, Prod.mk.injEq] at ha
    simp only [blockShapes, blocksStep, List.map_append, List.map_map, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha.1, h.1]; rfl
    · rw [ha.2.1, h.1]; rfl
    · rw [ha.2.2, h.1]; rfl

/-- **The blocks' shapes of `busBlocksRust` over `tablesRust`** are `blockShapesRust`, at six heights and rows. -/
theorem busBlocksRust_shapes {hs : List ℕ} {rows : List (BitVec 64)} (hh : hs.length = 6) (hr : rows.length = 6) :
    blockShapes (busBlocksRust tablesRust hs rows) = blockShapesRust := by
  have ht : tablesRust.length = 6 := by decide +kernel
  have key : ∀ (hs : List ℕ) (rows : List (BitVec 64)), hs.length = 6 → rows.length = 6 →
      ((tablesRust.zip hs).zip rows).map (·.1.1) = tablesRust := by
    intro hs rows h1 h2
    have e : ((tablesRust.zip hs).zip rows).map (·.1.1) = (((tablesRust.zip hs).zip rows).map Prod.fst).map
        Prod.fst := by rw [List.map_map]; rfl
    rw [e, List.map_fst_zip (by simp [h1, h2, ht]), List.map_fst_zip (by omega)]
  rw [blockShapesRust, busBlocksRust_eq, busBlocksRust_eq]
  exact shapes_fold _ _ (by rw [key _ _ hh hr, key _ _ (by simp) (by simp)]) _ _ rfl

/-- **Every table's height is the `log_rows` of one of its push blocks**, in `busBlocksRust` over `tablesRust`. -/
theorem busBlocksRust_heights {hs : List ℕ} {rows : List (BitVec 64)} (hh : hs.length = 6)
    (hr : rows.length = 6) : ∀ k (hk : k < hs.length),
      ∃ b ∈ (busBlocksRust tablesRust hs rows).1, b.owner = k ∧ b.logRows = hs[k] := by
  intro k hk
  have ht : tablesRust.length = 6 := by decide +kernel
  obtain ⟨hop, hne⟩ := tablesRust_push k (by omega)
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
  have hz : ((tablesRust[k]'(by omega), hs[k]), rows[k]'(by omega)) ∈ (tablesRust.zip hs).zip rows := by
    have hl : k < ((tablesRust.zip hs).zip rows).length := by simp; omega
    have := List.getElem_mem hl
    simpa using this
  rw [busBlocksRust_eq]
  exact ⟨_, (push_fold _ ([], [], [])).2 _ hz c hc, hop, rfl⟩

private theorem heights_of {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) :
    ∀ k (hk : k < l.tableLogHeights.length), ∃ b ∈ l.push, b.owner = k ∧ b.logRows = l.tableLogHeights[k] := by
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    have hf : tableLogFloorsRust.length = 6 := rfl
    exact busBlocksRust_heights (by simp [hrows, hf]) hrows

private theorem shape_of {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) :
    blockShapes (l.push, l.pull, l.count) = blockShapesRust := by
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    have hf : tableLogFloorsRust.length = 6 := rfl
    exact busBlocksRust_shapes (by simp [hrows, hf]) hrows

/-- **`build_layout`'s value satisfies `LayoutOkI`**, for every bytecode length, `log_memory` and six tables' row
    counts it accepts. -/
theorem buildLayoutRust_okI {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : LayoutOkI l :=
  ⟨LayoutOkModel.buildLayoutRust_ok h hrows, FormIdxGlue.buildLayoutRust_idxOk h, heights_of h hrows,
    shape_of h hrows⟩

/-- The `o`-th table of `tablesRust` has width `TABLE_WIDTHS[o]`, for every opcode `o < 6`. -/
theorem tablesRust_width : ∀ o < 6, (tablesRust.getD o default).width = tableWidthsRust.getD o 0 := by
  decide +kernel

/-- **An owner's width** in a `LayoutOkI` layout is `TABLE_WIDTHS[owner]`. -/
theorem LayoutOkI.tables_width {l : LayoutRust} (h : LayoutOkI l) {b : BusBlock}
    (hb : b ∈ l.push ++ l.pull ++ l.count) :
    (l.tables.getD b.owner default).width = tableWidthsRust.getD b.owner 0 := by
  rw [h.ok.tables]
  exact tablesRust_width _ (h.ok.blocks b hb).1

/-- **Every table's height is at most the push stacking's depth** (`table_sumcheck`'s P1, `TableSumcheckB.Shape.hEq`,
    its equality point being `verify_gkr_grand_products`' point of that depth). -/
theorem LayoutOkI.height_le_depth {l : LayoutRust} (h : LayoutOkI l) {k : ℕ} (hk : k < l.tableLogHeights.length) :
    l.tableLogHeights[k] ≤ (busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth := by
  obtain ⟨b, hb, -, hr⟩ := h.heights k hk
  rw [← hr]
  exact (LayoutOkModel.LayoutBounds.busLayoutOk h.ok.bounds).push.blocks b hb

end Rv64mc.Proof.Layout.LayoutOkB

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_okI' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_okI

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.LayoutOkI.tables_width' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.LayoutOkI.tables_width

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.LayoutOkI.height_le_depth' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.LayoutOkI.height_le_depth

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.blockShapesRust_bounds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.blockShapesRust_bounds
