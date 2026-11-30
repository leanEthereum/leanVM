/-
  Rv64mc.Table.BoolB1eFits

  The closed budgets of track B1e's no-abort contracts of `tables` and its builders are below `2 ^ 30` bytes, less
  than the image's heap from where `NEXT` starts (`HEAP_END - heapStart`, `heap_room`), so their `Fits` preconditions
  are satisfiable and the contracts are not vacuous: `flushes_set` (189, `setB bcR mcR`), `flushes_jump` (191,
  `JT (jJ …)`), `flushes_deref` (190, `DT (dJ cD sD)`), `flushes_arith` (188, `arT (bcA 0)` and `arT (bcA 1)`, its
  two call sites' opcodes), `flushes_keccak` (187, `kTC bcK`, its additive budget for `FlushesKeccakC.SpecC`; its
  first budget `kT bcK` exceeds `2 ^ 64`, `FlushesKeccakB.preB_false`), `tables` (175, `tB`, the sum of its
  callees' budgets, for `TablesB.SpecB`) and `build_layout` (45, `blBud c` for every outer loop's count `c ≤ 6`,
  `BuildLayoutBudB`), and `<Vec<Form> as Clone>::clone`'s (168, `cloneFormsBudget`, read from memory: `vfCost` of the
  Model's `Form`s, `CloneFormsBudB.budget_eq`) at every vector `build_layout` clones, and
  `Vec<BusBlock>::extend_trusted`'s (176, `etBudget`: at `build_layout`'s calls, with its capacity bound `capB`, at
  most `rsvK k` and the table's `pushC` or `pullC`). Each budget is closed, so the kernel evaluates it
  (`decide +kernel`); no tactic unfolds the sum.

  ## Main results

  * `heap_room`, `setFits`, `jumpFits`, `derefFits`, `arith0Fits`, `arith1Fits`, `keccakFits`, `tablesFits`,
    `buildLayoutFits`, `cloneFormsFits`, `cloneColFits`, `extendTrustedFits`
-/

import Rv64mc.Table.BoolB1e12
import Rv64mc.Proof.Layout.FlushesKeccakBudC
import Rv64mc.Proof.Layout.TablesBudB
import Rv64mc.Proof.Layout.BuildLayoutBudB
import Rv64mc.Proof.Layout.CloneFormsBudB
import Rv64mc.Final.MainSpec

namespace Rv64mc.Table.BoolB1eFits

open Rv64mc.Proof.Layout

/-- `2 ^ 30` bytes fit between `heapStart`, where `NEXT` starts, and the image's heap end. -/
theorem heap_room : 2 ^ 30 < 0x78000000 - heapStart.toNat := by decide

theorem setFits : FlushesSetB.setB FlushesSetB.bcR FlushesSetB.mcR < 2 ^ 30 := by decide +kernel

theorem jumpFits :
    FlushesJumpTailB.JT (FlushesJumpB.jJ FlushesJumpB.aN1 FlushesJumpB.aN2 FlushesJumpB.aF1 FlushesJumpB.aF2) <
      2 ^ 30 := by
  decide +kernel

theorem derefFits : FlushesDerefTailB.DT (FlushesDerefB.dJ FlushesDerefB.cD FlushesDerefB.sD) < 2 ^ 30 := by
  decide +kernel

theorem arith0Fits : FlushesArithB.arT (FlushesArithB.bcA 0#64) < 2 ^ 30 := by decide +kernel

theorem arith1Fits : FlushesArithB.arT (FlushesArithB.bcA 1#64) < 2 ^ 30 := by decide +kernel

theorem keccakFits : FlushesKeccakBudC.kTC FlushesKeccakBudB.bcK < 2 ^ 30 := by decide +kernel

theorem tablesFits : TablesBudB.tB < 2 ^ 30 := by decide +kernel

theorem buildLayoutFits : ∀ c, c ≤ 6 → BuildLayoutBudB.blBud c < 2 ^ 30 := BuildLayoutBudB.blFits

/-- `clone`'s budget (`vfCost`, `CloneFormsBudB.budget_eq`) of every `Vec<Form>` `build_layout` clones through
    `extend_trusted`: a table's `push` or `pull` coordinates. -/
theorem cloneFormsFits :
    ∀ t ∈ Model.tablesRust, ∀ v ∈ t.flushes.push ++ t.flushes.pull, BuildLayoutBudB.vfCost v < 2 ^ 30 := by
  decide +kernel

/-- `clone`'s budget of the count column's one-`Form` vector `build_layout` clones. -/
theorem cloneColFits : BuildLayoutBudB.vfCost [LeanVM.Protocol.Verifier.Form.col 0 0] < 2 ^ 30 := by
  decide +kernel

/-- `extend_trusted`'s budget (`ExtendTrustedBParts.etBudget`) at `build_layout`'s calls on table `k`: `reserve`'s
    charge at most `rsvK k` and the clones of the table's `push` or `pull` coordinates (`CloneFormsBudB.srcB_eq`). -/
theorem extendTrustedFits : ∀ k, k < 6 →
    BuildLayoutBudB.rsvK k + BuildLayoutBudB.pushC.getD k 0 < 2 ^ 30 ∧
      BuildLayoutBudB.rsvK k + BuildLayoutBudB.pullC.getD k 0 < 2 ^ 30 := by
  decide +kernel

end Rv64mc.Table.BoolB1eFits

/-- info: 'Rv64mc.Table.BoolB1eFits.heap_room' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.heap_room

/-- info: 'Rv64mc.Table.BoolB1eFits.setFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.setFits

/-- info: 'Rv64mc.Table.BoolB1eFits.jumpFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.jumpFits

/-- info: 'Rv64mc.Table.BoolB1eFits.derefFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.derefFits

/-- info: 'Rv64mc.Table.BoolB1eFits.arith0Fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.arith0Fits

/-- info: 'Rv64mc.Table.BoolB1eFits.arith1Fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.arith1Fits

/-- info: 'Rv64mc.Table.BoolB1eFits.keccakFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.keccakFits

/-- info: 'Rv64mc.Table.BoolB1eFits.tablesFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.tablesFits

/-- info: 'Rv64mc.Table.BoolB1eFits.buildLayoutFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.buildLayoutFits

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutBudB.pushC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutBudB.pushC_eq

/-- info: 'Rv64mc.Table.BoolB1eFits.cloneFormsFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.cloneFormsFits

/-- info: 'Rv64mc.Table.BoolB1eFits.cloneColFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.cloneColFits

/-- info: 'Rv64mc.Table.BoolB1eFits.extendTrustedFits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.extendTrustedFits
