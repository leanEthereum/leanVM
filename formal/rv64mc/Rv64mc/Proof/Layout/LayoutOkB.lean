/-
  Rv64mc.Proof.Layout.LayoutOkB

  `LayoutOk`: what `MainSpecB`'s later tracks need of a layout `build_layout` returned, stated once against the Model
  (`Model.LayoutRust`), so that the bus, table, Keccak and WHIR tracks take it as one hypothesis rather than each
  re-deriving facts about the layout's constant parts. Only the statement: its proof from
  `Model.buildLayoutRust`, and its transport to memory through `build_layout`'s second contract, are the plan in
  track B1e's defence. `Model.LayoutBounds` (the walk's sizes) is one of its fields.

  ## Main definitions

  * `kappasOf`, `LayoutOk`
-/

import Rv64mc.Model.Walk

namespace Rv64mc.Proof.Layout.LayoutOkB

open Rv64mc.Model

/-- The column kappas `build_layout` computes for a layout's sizes (`column_kappas`). -/
def kappasOf (l : LayoutRust) : List ℕ :=
  columnKappasRust tablesRust l.logMemory l.logBytecode l.tableLogHeights

/-- **What the later tracks need of a layout `build_layout` returned**: the walk's sizes (`LayoutBounds`); one
    placement per column, each committed column's `variables` its kappa and at most `stack_log`; `stack_log` at
    least `MIN_STACKED_LOG` and below `64`; the Keccak shape the heights give, `log_steps` in `[9, 30]`. -/
structure LayoutOk (l : LayoutRust) : Prop where
  bounds : LayoutBounds l
  columns : l.placements.length = (kappasOf l).length
  kappa : ∀ (c : ℕ) (q : PlacementRust), l.placements[c]? = some (some q) → (kappasOf l)[c]? = some q.variableCount
  vars : ∀ (c : ℕ) (q : PlacementRust), l.placements[c]? = some (some q) → q.variableCount ≤ l.stackLog
  stackLog : 16 ≤ l.stackLog ∧ l.stackLog < 64
  keccak : l.keccak = keccakShapeOf l.tableLogHeights ∧ 9 ≤ l.keccak.logSteps ∧ l.keccak.logSteps ≤ 30

end Rv64mc.Proof.Layout.LayoutOkB
