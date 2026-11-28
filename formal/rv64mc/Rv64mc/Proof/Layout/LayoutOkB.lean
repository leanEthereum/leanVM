/-
  Rv64mc.Proof.Layout.LayoutOkB

  `LayoutOk`: what `MainSpecB`'s later tracks need of a layout `build_layout` returned, stated once against the Model
  (`Model.LayoutRust`), so that the bus, table, Keccak and WHIR tracks take it as one hypothesis rather than each
  re-deriving facts about the layout: its sizes (`Model.LayoutBounds`, the walk's), its placements against the column
  kappas and `stack_log`, the Keccak shape, and its constant parts: the tables are `tablesRust` (so every opcode is
  below `6`, with `tablesRust`'s widths, paddings and forms) and every bus block's owner is a table's, with at most
  `16` coordinates. Facts of the constant `tablesRust` alone (its forms' column indices below the table's width) are
  not fields: `tables` carries them to a caller. Only the statement: its proof from `Model.buildLayoutRust`, and its
  transport to memory through `build_layout`'s second contract, are the plan in track B1e's defence.

  The facts of the constant `tablesRust` that `tables` carries are proved here, by kernel evaluation of the
  constant: every table's opcode below `6`, every flush's form indexing its table's columns only (`FormIdxOk`, what
  `Form::evaluate`'s no-abort contract asks, `ESumFormB.IdxOk`), every count column a column, every flush at most `16`
  coordinates.

  ## Main definitions

  * `kappasOf`, `LayoutOk`, `FormIdxOk`

  ## Main results

  * `tablesRust_opcode`, `tablesRust_idxOk`, `tablesRust_countColumns`, `tablesRust_coords`, `tablesRust_padding`
-/

import Rv64mc.Model.Walk

namespace Rv64mc.Proof.Layout.LayoutOkB

open Rv64mc.Model LeanVM.Protocol.Verifier

/-- The column kappas `build_layout` computes for a layout's sizes (`column_kappas`). -/
def kappasOf (l : LayoutRust) : List ℕ :=
  columnKappasRust tablesRust l.logMemory l.logBytecode l.tableLogHeights

/-- **What the later tracks need of a layout `build_layout` returned**: the walk's sizes (`LayoutBounds`); one
    placement per column, each committed column's `variables` its kappa and at most `stack_log`; `stack_log` at
    least `MIN_STACKED_LOG` and below `64`; the Keccak shape the heights give, `log_steps` in `[9, 30]`; the tables
    `tablesRust`; each bus block owned by a table (`owner < 6`) with at most `16` coordinates. -/
structure LayoutOk (l : LayoutRust) : Prop where
  bounds : LayoutBounds l
  columns : l.placements.length = (kappasOf l).length
  kappa : ∀ (c : ℕ) (q : PlacementRust), l.placements[c]? = some (some q) → (kappasOf l)[c]? = some q.variableCount
  vars : ∀ (c : ℕ) (q : PlacementRust), l.placements[c]? = some (some q) → q.variableCount ≤ l.stackLog
  stackLog : 16 ≤ l.stackLog ∧ l.stackLog < 64
  keccak : l.keccak = keccakShapeOf l.tableLogHeights ∧ 9 ≤ l.keccak.logSteps ∧ l.keccak.logSteps ≤ 30
  tables : l.tables = tablesRust
  blocks : ∀ b ∈ l.push ++ l.pull ++ l.count, b.owner < 6 ∧ b.coordinates.length ≤ 16

/-- **A form reads only the first `w` columns**: every monomial index below `w`. -/
def FormIdxOk (w : ℕ) (f : Form) : Prop := ∀ t ∈ f.terms, ∀ i ∈ t.1, i < w

instance (w : ℕ) (f : Form) : Decidable (FormIdxOk w f) := by unfold FormIdxOk; infer_instance

theorem tablesRust_opcode : ∀ t ∈ tablesRust, t.opcode < 6 := by decide +kernel

theorem tablesRust_idxOk : ∀ t ∈ tablesRust, ∀ c ∈ t.flushes.push ++ t.flushes.pull, ∀ f ∈ c, FormIdxOk t.width f := by
  decide +kernel

theorem tablesRust_countColumns : ∀ t ∈ tablesRust, ∀ l ∈ t.countColumns, l < t.width := by decide +kernel

theorem tablesRust_coords : ∀ t ∈ tablesRust, ∀ c ∈ t.flushes.push ++ t.flushes.pull, c.length ≤ 16 := by
  decide +kernel

/-- Every padding row is a row of its table: what `verify_bus_balance` evaluates the bus forms at. -/
theorem tablesRust_padding : ∀ t ∈ tablesRust, t.padding.length = t.width := by decide +kernel

end Rv64mc.Proof.Layout.LayoutOkB

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.tablesRust_idxOk' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.tablesRust_idxOk

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.tablesRust_opcode' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.tablesRust_opcode

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.tablesRust_countColumns' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.tablesRust_countColumns

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.tablesRust_coords' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.tablesRust_coords

/-- info: 'Rv64mc.Proof.Layout.LayoutOkB.tablesRust_padding' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.LayoutOkB.tablesRust_padding
