/-
  Rv64mc.Proof.Layout.BuildLayoutBudB

  The budget of `build_layout` (45) with no abort, as a function of the outer loop's count `c = min(rows, 6)`
  (`a4`, the announced rows' length), and the bound on the rows' length its caller supplies.

  `blBud c` is the sum of its callees' budgets in call order:

  * `hB c`: the heights' block `alloc(8 c)` (`AllocB.allocBudget`) and its `reserve(c)` at capacity `c`, length `0`
    (`ReserveB.reserveBudget 8`);
  * `TablesBudB.tB`: `tables`;
  * `outerB c`: the outer loop's tables `k < c`, each `tabK k`: three `Vec<BusBlock>::reserve`s (`push`'s and
    `pull`'s inside `extend_trusted`, `count`'s), each at most `rsvK k`, the clones of the table's `push` and `pull`
    coordinates (`pushC`, `pullC`) and, per count column (`countN`), `alloc(24)`, `col` and the clone of its
    one-`Form` vector (`cntCol`);
  * `ckB`: `column_kappas` over the six tables (`ColumnKappasB.ckBudget`);
  * `stB`: `stack` over the `nK = 158` kappas (`StackB.stBudget`);
  * `plB`: the placements, `alloc(96)` and at most `nK` growths by `do_reserve_and_handle` of a full vector of
    24-byte `Option<Placement>`s of capacity at most `nK` (`GrowAmortizedB.gaBudget`).

  `keccak_shape`, `next`, `count_columns`, the drops and `memcpy` allocate nothing.

  The clone constants are the Model's tables' (`Model.tablesRust`), each `Vec<Form>`'s clone charged as
  `FormSizeB.cloneFormsBudget` charges it (`vfCost`): `pushC_eq`, `pullC_eq`, `countN_eq` by kernel evaluation.
  `rsvK k` bounds a `BusBlock` vector's `reserve` at table `k`: its capacity there at most `capB k = 64 * 2 ^ k`
  (empty at the loop's entry; each table's call moves it at most to `max(2 cap, len + additional, 8)`, with
  `len + additional` at most `56` for each of the three, so `capB_step` keeps the bound table by table), its length
  and `additional` at most `56`. For `count` the step is `reserve`'s `ReservePostB` at `build_layout`'s own call;
  for `push` and `pull` the `reserve` is inside `extend_trusted`, whose no-abort post gives the same step
  (`ExtendTrustedBParts.PostKB`'s `CapStep`).

  The caller's bound (`RowsB`): at least six rows, as `walk` passes `N_TABLES = 6` (`announced[1..1 + N_TABLES]`);
  `keccak_shape` reads the sixth height, so with fewer `build_layout` aborts. Under it `c = 6`.

  ## Main definitions

  * `capB`, `rsvK`, `pushC`, `pullC`, `countN`, `cntCol`, `tabK`, `outerB`, `hB`, `ckB`, `nK`, `stB`, `plB`,
    `blBud`, `blBudget`, `RowsB`, `formCost`, `vfCost`

  ## Main results

  * `capB_step`, `pushC_eq`, `pullC_eq`, `countN_eq`, `nK_eq`, `blBudget_of_rows`, `blFits`
-/

import Rv64mc.Proof.Layout.TablesBudB
import Rv64mc.Proof.Layout.ColumnKappasB
import Rv64mc.Proof.Layout.StackB
import Rv64mc.Model.Layout

namespace Rv64mc.Proof.Layout.BuildLayoutBudB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV
open LeanVM.Protocol.Verifier (Form)

/-- A `Form`'s clone, as `FormSizeB.formBudget` charges it: its terms' block and each term's monomial. -/
def formCost (f : Form) : Nat := 40 * f.terms.length + 7 + (f.terms.map fun t => 8 * t.1.length + 7).sum

/-- A `Vec<Form>`'s clone, as `FormSizeB.cloneFormsBudget` charges it. -/
def vfCost (v : List Form) : Nat := 24 * v.length + 7 + (v.map formCost).sum

/-- The clones of each table's `push` coordinates. -/
def pushC : List Nat := [2427, 2522, 1443, 2703, 2545, 18097]

/-- The clones of each table's `pull` coordinates. -/
def pullC : List Nat := [2427, 2522, 1443, 2703, 2293, 17341]

/-- Each table's count columns. -/
def countN : List Nat := [4, 4, 2, 4, 4, 27]

theorem pushC_eq : Model.tablesRust.map (fun t => (t.flushes.push.map vfCost).sum) = pushC := by decide +kernel

theorem pullC_eq : Model.tablesRust.map (fun t => (t.flushes.pull.map vfCost).sum) = pullC := by decide +kernel

theorem countN_eq : Model.tablesRust.map (fun t => t.countColumns.length) = countN := by decide +kernel

/-- A count column: `alloc(24)`, `col`'s `62`, the clone of the one-`Form` vector `[col(local, 0)]`. -/
def cntCol : Nat := (24 + 7) + 62 + vfCost [Form.col 0 0]

/-- A `BusBlock` vector's capacity at table `k`, at most. -/
def capB (k : Nat) : Nat := 64 * 2 ^ k

/-- A `Vec<BusBlock>::reserve` at table `k`: `reserveBudget 48` at capacity `capB k`, length and `additional` `56`. -/
def rsvK (k : Nat) : Nat := (2 * capB k + 56 + 56 + 8) * 48 + 7

/-- **The capacity bound kept across a table**: a capacity step (at most twice the capacity, the length and
    `additional`, or `8`) from a capacity at most `capB k`, with the length and `additional` at most `56`, ends at
    most `capB (k + 1)`. -/
theorem capB_step {c c' l k : Nat} (hs : c' ≤ 2 * c ∨ c' ≤ l ∨ c' ≤ 8) (hc : c ≤ capB k) (hl : l ≤ 56) :
    c' ≤ capB (k + 1) := by
  unfold capB at *
  rw [Nat.pow_succ]
  have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  generalize 2 ^ k = P at *
  omega

/-- Table `k`'s pass of the outer loop. -/
def tabK (k : Nat) : Nat := 3 * rsvK k + pushC.getD k 0 + pullC.getD k 0 + countN.getD k 0 * cntCol

/-- The outer loop over `c` tables. -/
def outerB (c : Nat) : Nat := ((List.range c).map tabK).sum

/-- The heights: `alloc(8 c)` and `reserve(c)` at capacity `c`, length `0`. -/
def hB (c : Nat) : Nat := (8 * c + 7) + ((2 * c + 0 + c + 8) * 8 + 7)

/-- `column_kappas` over the six tables. -/
def ckB : Nat := 47 + 6 * ColumnKappasB.ckCost 6

/-- The kappas' count: the five global columns and every table's width. -/
def nK : Nat := 158

theorem nK_eq (lm lb : Nat) (hs : List Nat) : (Model.columnKappasRust Model.tablesRust lm lb hs).length = nK := by
  simp [Model.columnKappasRust, Model.tablesRust, Model.TableRust.width, Model.tableWidthsRust, nK]
  decide +kernel

/-- `stack` over the kappas. -/
def stB : Nat := StackB.stBase nK + 56 * nK + 92

/-- The placements: `alloc(96)` and at most `nK` growths of a full vector of capacity at most `nK`. -/
def plB : Nat := (96 + 7) + nK * ((2 * nK + nK + 1 + 8) * 24 + 7)

/-- **The budget of `build_layout`** for an outer loop over `c` tables. -/
def blBud (c : Nat) : Nat := hB c + TablesBudB.tB + outerB c + ckB + stB + plB

/-- `blBud` at `c = min(rows, 6)`, `a4` the rows' length. -/
def blBudget (regs : Reg → Word) (_m : MachineState) : Nat := blBud (min (regs .x14).toNat 6)

/-- **The caller's bound on the rows' length**: at least six (`walk` passes six). -/
def RowsB (regs : Reg → Word) : Prop := 6 ≤ (regs .x14).toNat

theorem blBudget_of_rows {regs : Reg → Word} (h : RowsB regs) (m : MachineState) : blBudget regs m = blBud 6 := by
  unfold blBudget RowsB at *; rw [Nat.min_eq_right h]

/-- **The budget is below `2 ^ 30`** for every outer loop's count `c ≤ 6`. -/
theorem blFits : ∀ c, c ≤ 6 → blBud c < 2 ^ 30 := by decide +kernel

end Rv64mc.Proof.Layout.BuildLayoutBudB
