module

public import ProverAsm.Model.Layout.Flushes
public import ProverAsm.Model.Layout.Stack
public import ProverAsm.Model.Layout.Verifier.Equiv
import Mathlib.Tactic.IntervalCases

/-!
# `layout_of`, as the Rust builds it

`cpu::layout::layout_of` (`crates/prover/lean_vm_core/src/cpu/layout.rs`): the public layout of a
run, from the bytecode's and the memory's log-sizes and each table's row count. Each table's height
(`table_log_heights`); the bus blocks, the framework's three on each side (the boundary state, the
memory, the bytecode, `Block::full`), then table by table its pushes and pulls (`tables::flushes`,
the verifier's forms made coordinates by `coord`, their terms in key order) and a count block per read-count column
(`Table::count_columns`), each tuple moved to the table's global columns (`offset_coords`); the
stack's placements (`stacked_placements`).

`layoutOf_eq` proves it `buildLayout`'s: the same heights, the framework blocks then `buildLayout`'s
table blocks with each form made a coordinate on the global columns (`blockOf`), and the same
placements, but for the columns on a slot of `q_keccak`, which the prover places nowhere; the
stack's log-size and lanes; `layoutOf_keccakInputs_none`: the `KECCAK` input lanes, on slots of `q_keccak`, have
no placement, for every program. `blockOf_value` proves each such coordinate the block's form at the
table's row. The framework blocks' values against the bus phase's (`stateTabA`, `memTabA`,
`bcTabA`) are the bus leaves' concern.
-/

@[expose] public section

namespace ProverAsm.Model.Layout

open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier

/-- `leaf::Block`: `2^kappa` rows, the first `rows` of which flush the tuple `coords`. -/
structure Block where
  kappa : Nat
  rows : Nat
  coords : List Coord
  deriving Inhabited, BEq

/-- `Block::full`: a block every row of which flushes. -/
def Block.full (kappa : Nat) (coords : List Coord) : Block := ⟨kappa, 2 ^ kappa, coords⟩

/-- `witness::StackShape`: the stack's log-size and the lanes its commitment encodes. -/
structure StackShape where
  mu : Nat
  nLanes : Nat
  deriving Inhabited, BEq, DecidableEq

/-- `cpu::layout::Layout`. -/
structure LayoutRs where
  push : List Block
  pull : List Block
  count : List Block
  placements : List (Option Placement)
  shape : StackShape
  taus : Vector Nat 6
  rows : Vector Nat 6
  deriving Inhabited

/-- The bytecode's block with the count `count`: the separator, the index, the count, then the
stacked bytecode's slots from `3` to `2^BUS_BITS`. -/
def bytecodeBlock (logBytecode : Nat) (count : Coord) : Block :=
  let coords := [Coord.const sepBytecode.c0, .index, count]
  Block.full logBytecode
    (coords ++ (List.range (2 ^ busBits - coords.length)).map fun s ↦ .pub (coords.length + s))

/-- The framework's pushes: the start state `(1, 1)`, the memory's seed at count one, the
bytecode's seed at count one. -/
def frameworkPush (logBytecode logMem : Nat) : List Block :=
  [Block.full 0 [.const sepState.c0, .const 1, .const 1],
    Block.full logMem
      [.const sepMem.c0, .index, .const 1, .col memory0, .col memory1, .col memory2],
    bytecodeBlock logBytecode (.const 1)]

/-- The framework's pulls: the final state `(g^(B-1), 1)`, the memory and the bytecode at their
final counts. -/
def frameworkPull (logBytecode logMem : Nat) : List Block :=
  [Block.full 0 [.const sepState.c0, .const (g ^ (2 ^ logBytecode - 1)), .const 1],
    Block.full logMem
      [.const sepMem.c0, .index, .col memoryFinalCounters, .col memory0, .col memory1,
        .col memory2],
    bytecodeBlock logBytecode (.col bytecodeFinalCounters)]

/-- `tables::flushes`: each table's pushes and pulls, the verifier's forms (`verifier::layout::
tables`, `Verifier.tablesRs`) made coordinates from their terms in key order (`Form::terms`). -/
def flushesRs : List (List (List Coord) × List (List Coord)) := Verifier.tablesFlushesRs

/-- `Table::count_columns` of the prover's tables, in order: `arith`'s, `arith`'s, `set`'s,
`deref`'s, `jump`'s, and `keccakt`'s `consecutive(R0)` up to `N`. -/
def countColumnsRs : List (List Nat) :=
  [[11, 12, 13, 14], [11, 12, 13, 14], [6, 7], [11, 12, 13, 14], [8, 9, 10, 11],
    (List.range (keccakCounts + 1)).map (keccakCnt + ·)]

/-- `layout_of`. The tables' loop appends, for table `t`, its pushes, pulls and count blocks, at
height `taus[t]` and `rows[t]` rows, moved to its global columns. -/
def layoutOf (logBytecode logMem : Nat) (rows : Vector Nat 6) : LayoutRs :=
  let heights := tableLogHeightsRs rows.toList
  let taus : Vector Nat 6 := Vector.ofFn fun t ↦ heights.getD t 0
  let step := fun (acc : List Block × List Block × List Block)
      (x : (List Nat × List (List Coord) × List (List Coord)) × Nat) ↦
    let base := globalColumnBases.getD x.2 0
    let block := fun coords : List Coord ↦
      ({ kappa := taus.toList.getD x.2 0, rows := rows.toList.getD x.2 0,
         coords := coords.map (offsetCoord base) } : Block)
    (acc.1 ++ x.1.2.1.map block, acc.2.1 ++ x.1.2.2.map block,
      acc.2.2 ++ x.1.1.map fun c ↦ block [.col c])
  let (push, pull, count) := (countColumnsRs.zip flushesRs).zipIdx.foldl step
    (frameworkPush logBytecode logMem, frameworkPull logBytecode logMem, [])
  let (placements, mu, nLanes) := stackedPlacementsRs logMem logBytecode taus.toList
  ⟨push, pull, count, placements, ⟨mu, nLanes⟩, taus, rows⟩

/-! ## The model is `buildLayout`'s -/

/-- A verifier's table block as the prover's: its height and rows, its forms made coordinates on
its owner's global columns, each form's terms in key order (`FormRs.ofForm`), as the Rust's
`BTreeMap` holds them. -/
def blockOf (b : BusBlock) : Block :=
  ⟨b.logRows, b.rows, b.coordinates.map fun f ↦
    offsetCoord (globalColumnBases.getD b.owner 0) (coordOf ⟨(Verifier.FormRs.ofForm f).terms⟩)⟩

/-- The prover's read-count columns are the verifier's, the columns named `cnt…`: `simp` reads
each column name's prefix. -/
theorem countColumnsRs_eq : countColumnsRs = tables.map Table.countColumns := by
  simp [countColumnsRs, tables, Table.countColumns, arithColumns, setColumns, derefColumns,
    jumpColumns, keccakColumns, keccakHead, laneNames, List.range_succ, decimalNumeral,
    keccakOutputWords, keccakInputWords, keccakCounts, keccakCnt, keccakInw, keccakOut, keccakIn,
    windowOffsets, iwPartLo, keccakFlagCount, valueWords, keccakReadCells, keccakStateCells,
    keccakReads, keccakCapCells, keccakSlotCells]

theorem tables_shaped : ∀ t ∈ tables, FShaped t.flushes := by
  simp only [tables, List.mem_cons, List.not_mem_nil, or_false]
  rintro t (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [flushesArith_shaped _ _, flushesArith_shaped _ _, flushesSet_shaped,
    flushesDeref_shaped, flushesJump_shaped, flushesKeccak_shaped]

/-- Every form of every bus block of the tables is shaped. -/
theorem busBlocks_shaped (heights rows : List Nat) :
    ∀ b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++
      (busBlocks heights rows).2.2, ∀ f ∈ b.coordinates, Shaped f := by
  intro b hb f hf
  simp only [busBlocks, List.mem_append, List.mem_flatMap, List.mem_map] at hb
  rcases hb with (⟨⟨t, h, n⟩, ht, c, hc, rfl⟩ | ⟨⟨t, h, n⟩, ht, c, hc, rfl⟩) |
    ⟨⟨t, h, n⟩, ht, l, _, rfl⟩
  · exact (tables_shaped t (List.of_mem_zip ht).1).1 c hc f hf
  · exact (tables_shaped t (List.of_mem_zip ht).1).2 c hc f hf
  · simp only [List.mem_singleton] at hf
    subst hf
    exact shaped_col _ _

/-- **A table block's coordinates are its forms**: each coordinate of `blockOf b`, at a row of
`K` words of the global columns, is its form at the owner's row. -/
theorem blockOf_value {heights rows : List Nat} {b : BusBlock}
    (hb : b ∈ (busBlocks heights rows).1 ++ (busBlocks heights rows).2.1 ++
      (busBlocks heights rows).2.2) (col : Nat → K) :
    (blockOf b).coords.map (fun c ↦ ofK (c.value col)) =
      b.coordinates.map fun f ↦
        f.evaluate fun i ↦ ofK (col (globalColumnBases.getD b.owner 0 + i)) := by
  rw [blockOf, List.map_map]
  refine List.map_congr_left fun f hf ↦ ?_
  rw [Function.comp_apply, value_offsetCoord,
    Verifier.value_coordOf_ofForm f (busBlocks_shaped heights rows b hb f hf)]

/-- A count block's column as a coordinate. -/
@[simp] theorem coordOf_col (l : Nat) : coordOf (Form.col l) = .col l := by
  have h1 : gpow 0 = 1 := by rw [gpow, E.pow_eq_powBySquaring]; rfl
  have hne : ((1 : E) != 0) = true := bne_iff_ne.mpr one_ne_zero
  simp only [coordOf, Form.col, h1, List.filter_cons, hne, ↓reduceIte, List.filter_nil,
    List.map_cons, List.map_nil, coordTerm, E.c0_one]

/-- A count block's column, its one term already in key order, as a coordinate. -/
@[simp] theorem coordOf_ofForm_col (l : Nat) :
    coordOf ⟨(Verifier.FormRs.ofForm (Form.col l)).terms⟩ = .col l :=
  coordOf_col l

/-- What `buildLayout` returns: one row count per table, and the layout's heights, bus blocks and
placements from them. -/
theorem buildLayout_some {bytecode : List K} {logMemory : Nat} {tableRows : List Nat} {L : Layout}
    (h : buildLayout bytecode logMemory tableRows = some L) :
    tableRows.length = tables.length ∧ L.logMemory = logMemory ∧
      L.tableLogHeights =
        List.zipWith (fun rows floor ↦ max (log2Ceil rows) floor) tableRows tableLogFloors ∧
      busBlocks L.tableLogHeights tableRows = (L.push, L.pull, L.count) ∧
      placementsOf (columnKappas logMemory L.logBytecode L.tableLogHeights) =
        (L.placements, L.stackLog, L.stackLanes) := by
  unfold buildLayout at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · next hc =>
      cases h
      exact ⟨hc.2.2.2.2.2, rfl, rfl, rfl, rfl⟩
    · exact absurd h (by simp)

private theorem toList_ofFn_getD (l : List Nat) (hl : l.length = 6) :
    (Vector.ofFn fun t : Fin 6 ↦ l.getD t 0).toList = l := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- **`layout_of` is `buildLayout`'s layout**: on the sizes `buildLayout` accepts, the same table
heights; the framework's blocks, then `buildLayout`'s table blocks made the prover's (`blockOf`),
on each side; the same placements, but for the columns on a slot of `q_keccak`, which the prover
places nowhere; the same stack log-size and committed lanes. -/
theorem layoutOf_eq {bytecode : List K} {logMemory : Nat} {rows : Vector Nat 6} {L : Layout}
    (h : buildLayout bytecode logMemory rows.toList = some L) :
    let R := layoutOf L.logBytecode logMemory rows
    R.taus.toList = L.tableLogHeights ∧
      R.push = frameworkPush L.logBytecode logMemory ++ L.push.map blockOf ∧
      R.pull = frameworkPull L.logBytecode logMemory ++ L.pull.map blockOf ∧
      R.count = L.count.map blockOf ∧
      R.placements =
        L.placements.zipIdx.map (fun (p, c) ↦ if (keccakSlot c).isSome then none else p) ∧
      R.shape = ⟨L.stackLog, L.stackLanes⟩ := by
  obtain ⟨_, _, hH, hB, hP⟩ := buildLayout_some h
  have hlen : (tableLogHeightsRs rows.toList).length = 6 := by
    simp [tableLogHeightsRs, tableLogFloors]
  have htaus : (Vector.ofFn fun t : Fin 6 ↦ (tableLogHeightsRs rows.toList).getD t 0).toList =
      L.tableLogHeights := by
    rw [toList_ofFn_getD _ hlen, tableLogHeightsRs_eq, hH]
  dsimp only [layoutOf]
  rw [htaus, stackedPlacementsRs_eq, hP]
  dsimp only
  rw [show L.push = (busBlocks L.tableLogHeights rows.toList).1 by rw [hB],
    show L.pull = (busBlocks L.tableLogHeights rows.toList).2.1 by rw [hB],
    show L.count = (busBlocks L.tableLogHeights rows.toList).2.2 by rw [hB]]
  refine ⟨rfl, ?_, ?_, ?_, rfl, rfl⟩
  all_goals
    have hhs : L.tableLogHeights.length = 6 := by rw [hH]; simp [tableLogFloors]
    have hrs : rows.toList.length = 6 := by simp
    generalize L.tableLogHeights = hs at *
    generalize rows.toList = rs at *
    match hs, rs, hhs, hrs with
    | [h0, h1, h2, h3, h4, h5], [r0, r1, r2, r3, r4, r5], _, _ =>
      simp [busBlocks, tables, countColumnsRs_eq, flushesRs, Verifier.tablesFlushesRs_eq, blockOf,
        Function.comp_def,
        List.zipIdx_cons, opXor, opMul, opSet, opDeref, opJump, opKeccak]

/-- **`layout_of` places no `KECCAK` input lane** (global columns `91` to `115`), for every program: each is on a
slot of `q_keccak`, which `stacked_blocks` leaves out (`crates/verifier/src/layout.rs:819`). -/
theorem layoutOf_keccakInputs_none (logBytecode logMem : Nat) (rows : Vector Nat 6) {c : Nat} (h1 : 91 ≤ c)
    (h2 : c < 116) : (layoutOf logBytecode logMem rows).placements.getD c none = none := by
  have hs : (keccakSlot c).isSome := by interval_cases c <;> decide
  simp only [layoutOf, stackedPlacementsRs_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  cases (placementsOf _).1[c]? <;> simp [hs]

end ProverAsm.Model.Layout

end
