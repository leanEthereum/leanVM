/-
  Rv64mc.Proof.Layout.LayoutOkI

  `LayoutOkB.LayoutOkI` (in `LayoutOkB`'s namespace): `LayoutOk` and, as a field beside it, the bus blocks'
  coordinates reading only their owner table's columns (`FormIdxOk`, `FormIdxGlue.buildLayoutRust_idxOk`).
  `LayoutOk` cannot give the second
  (`LayoutOkModel.mem_busBlocksRust` drops the count blocks' coordinates), so it is proved where `build_layout`'s
  equation is in hand (`buildLayoutRust_okI`, beside `LayoutOkModel.buildLayoutRust_ok`) and carried with
  `LayoutOk` to `table_sumcheck`, whose forms `verify_bus_balance` builds from those coordinates. `tables_width`
  states an owner table's width as `TABLE_WIDTHS[owner]`, what `table_sumcheck`'s no-abort precondition reads.

  ## Main definitions

  * `LayoutOkI`

  ## Main results

  * `buildLayoutRust_okI`, `tablesRust_width`, `LayoutOkI.tables_width`
-/

import Rv64mc.Proof.Layout.FormIdxGlue
import Rv64mc.Proof.Layout.LayoutOkModel

namespace Rv64mc.Proof.Layout.LayoutOkB

open Rv64mc.Model LeanVM.Protocol.Verifier

/-- **`LayoutOk` and the blocks' coordinates**: every coordinate of every bus block reads only its owner table's
    columns. -/
structure LayoutOkI (l : LayoutRust) : Prop where
  ok : LayoutOk l
  idx : ∀ b ∈ l.push ++ l.pull ++ l.count, ∀ c ∈ b.coordinates, FormIdxOk (l.tables.getD b.owner default).width c

/-- **`build_layout`'s value satisfies `LayoutOkI`**, for every bytecode length, `log_memory` and six tables' row
    counts it accepts. -/
theorem buildLayoutRust_okI {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : LayoutOkI l :=
  ⟨LayoutOkModel.buildLayoutRust_ok h hrows, FormIdxGlue.buildLayoutRust_idxOk h⟩

/-- The `o`-th table of `tablesRust` has width `TABLE_WIDTHS[o]`, for every opcode `o < 6`. -/
theorem tablesRust_width : ∀ o < 6, (tablesRust.getD o default).width = tableWidthsRust.getD o 0 := by
  decide +kernel

/-- **An owner's width** in a `LayoutOkI` layout is `TABLE_WIDTHS[owner]`. -/
theorem LayoutOkI.tables_width {l : LayoutRust} (h : LayoutOkI l) {b : BusBlock}
    (hb : b ∈ l.push ++ l.pull ++ l.count) :
    (l.tables.getD b.owner default).width = tableWidthsRust.getD b.owner 0 := by
  rw [h.ok.tables]
  exact tablesRust_width _ (h.ok.blocks b hb).1

end Rv64mc.Proof.Layout.LayoutOkB

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_okI' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.buildLayoutRust_okI

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.LayoutOkI.tables_width' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.LayoutOkI.tables_width
