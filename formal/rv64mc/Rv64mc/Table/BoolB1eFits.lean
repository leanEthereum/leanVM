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
  `Vec<BusBlock>::extend_trusted`'s (176, `etBudget`: at `build_layout`'s calls, with the capacity at most `capB k`,
  which its post's capacity step keeps table by table, at most `rsvK k` and the table's `pushC` or `pullC`,
  `etBudget_lt`). Each closed budget the kernel evaluates (`decide +kernel`); no tactic unfolds the sum.

  ## Main results

  * `heap_room`, `setFits`, `jumpFits`, `derefFits`, `arith0Fits`, `arith1Fits`, `keccakFits`, `tablesFits`,
    `buildLayoutFits`, `cloneFormsFits`, `cloneColFits`, `extendTrustedFits`,
    `etBudget_lt`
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

theorem et_le {cap len n S C A B X : Nat} (h1 : (2 * C + 56 + 56 + 8) * 48 + 7 + A < X)
    (h2 : (2 * C + 56 + 56 + 8) * 48 + 7 + B < X) (hc : cap ≤ C) (hl : len + n ≤ 56) (hs : S = A ∨ S = B) :
    (2 * cap + len + n + 8) * 48 + 7 + S < X := by
  have h : 2 * cap + len + n + 8 ≤ 2 * C + 56 + 56 + 8 := by
    have := Nat.mul_le_mul_left 2 hc
    refine Nat.add_le_add_right ?_ 8
    rw [Nat.add_assoc]
    exact Nat.add_le_add this (Nat.le_trans hl (Nat.le_add_right 56 56))
  have h' := Nat.add_le_add_right (Nat.mul_le_mul_right 48 h) 7
  rcases hs with rfl | rfl
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h' _) h1
  · exact Nat.lt_of_le_of_lt (Nat.add_le_add_right h' _) h2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV in
/-- **`extend_trusted`'s budget at `build_layout`'s calls is below `2 ^ 30`**: at table `k`, the vector's capacity at
    most `capB k` (`CloneFormsBudB.capStep_capB`, table by table), its length and the count at most `56`, and the
    sources' clones the table's `pushC` or `pullC` (`CloneFormsBudB.srcsB_eq` with `pushC_eq`, `pullC_eq`). -/
theorem etBudget_lt {regs : Reg → Word} {m : MachineState} {k : Nat} (hk : k < 6)
    (hc : (vecCap m (regs .x10)).toNat ≤ BuildLayoutBudB.capB k)
    (hl : (vecLen m (regs .x10)).toNat + ExtendTrustedT.cnt regs m ≤ 56)
    (hs : ExtendTrustedBParts.srcsB m (m.getMem (regs .x11)) (ExtendTrustedT.cnt regs m) =
        BuildLayoutBudB.pushC.getD k 0 ∨
      ExtendTrustedBParts.srcsB m (m.getMem (regs .x11)) (ExtendTrustedT.cnt regs m) =
        BuildLayoutBudB.pullC.getD k 0) :
    ExtendTrustedBParts.etBudget regs m < 2 ^ 30 := by
  unfold ExtendTrustedBParts.etBudget ExtendTrustedBParts.rsvE
  exact et_le (extendTrustedFits k hk).1 (extendTrustedFits k hk).2 hc hl hs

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

/-- info: 'Rv64mc.Table.BoolB1eFits.etBudget_lt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB1eFits.etBudget_lt
