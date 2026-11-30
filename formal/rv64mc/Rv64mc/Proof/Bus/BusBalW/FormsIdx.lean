/-
  Rv64mc.Proof.Bus.BusBalW.FormsIdx

  **`FormsIdxOk`**: `verify_bus_balance`'s (index 48) mirror returns forms whose monomial indices are its blocks'
  coordinates' indices, so below `2^64` when those are (`formsIdx_of_idxBound`, from `BcBound`'s `IdxBound`s) and, on
  a `build_layout` result, below their row's table's width (`formsRowsIdx_of_built`) and so below `2^64`
  (`formsIdxOk`). `walk` owes `table_sumcheck`'s (54) `TableSumcheckW.Bounds` on these forms (`bounds_of_built`, with
  the heights' half as a hypothesis). The forms start empty and change only by `add_scaled` of a block's form
  (`FormIdxGlue.rowsIdxOk_foldl_sideStep`); the run is cut by `vbb_run`.

  ## Main results

  * `vbb_fromFw`, `formsRowsIdx`, `formsIdx_of_idxBound`, `formsRowsIdx_of_built`, `formsIdxOk`, `bounds_of_built`
-/

import Rv64mc.Proof.Bus.BusBalW.Run
import Rv64mc.Proof.Bus.BusBalW.Defs
import Rv64mc.Proof.Bus.TableSumcheckW.FDefs
import Rv64mc.Proof.Layout.FormIdxGlue

namespace Rv64mc.Proof.Bus.BusBalW

open Rv64mc.Model LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Proof.Layout.LayoutOkB (FormIdxOk)
open Rv64mc.Proof.Layout.FormIdxGlue (rowsIdxOk_foldl_sideStep)

/-- Forms row by row: row `k`'s read only the first `W k` columns. -/
def RowsIdx (W : ℕ → ℕ) (forms : List (List Form)) : Prop :=
  ∀ k (hk : k < forms.length), ∀ f ∈ forms[k], FormIdxOk (W k) f

/-- Blocks whose coordinates read only their owner's first `W owner` columns. -/
def BlocksIdx (W : ℕ → ℕ) (bs : List BusBlock) : Prop :=
  ∀ b ∈ bs, ∀ c ∈ b.coordinates, FormIdxOk (W b.owner) c

private theorem run_bind_some {α β : Type} {x : TM α} {f : α → TM β} {t t' : TState} {b : β}
    (h : (x >>= f).run t = some (b, t')) : ∃ a t1, (f a).run t1 = some (b, t') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, t1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨a, t1, h⟩

/-- **The run's value is `fromFw`'s** at some head's values, share and bytecode point. -/
theorem vbb_fromFw {l : LayoutRust} {bc : BytecodeRust} {t t' : TState} {bus : BusResultRust}
    (h : (verifyBusBalanceRust l bc).run t = some (bus, t')) : ∃ v share bp, fromFw l v share bp = some bus := by
  rw [vbb_run] at h
  obtain ⟨⟨v, t1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [fromShare] at h
  obtain ⟨share, t2, h⟩ := run_bind_some h
  obtain ⟨⟨sp, cl⟩, t3, h⟩ := run_bind_some h
  obtain ⟨bv, t4, h⟩ := run_bind_some h
  obtain ⟨-, t5, h⟩ := run_bind_some h
  rw [ofOption_run] at h
  obtain ⟨bus', hb, he⟩ := Option.map_eq_some_iff.1 h
  cases he
  exact ⟨v, share, _, hb⟩

/-- A side keeps `RowsIdx` when its blocks are `BlocksIdx`. -/
theorem sideRust_rowsIdx {W : ℕ → ℕ} {tables : List TableRust} {point treeValues : List E}
    {forms : List (List Form)} {k : ℕ} {s : SideP} {r : List (List Form) × E} (hf : RowsIdx W forms)
    (hb : BlocksIdx W s.blocks)
    (h : sideRust tables point treeValues forms k s.blocks s.layout s.fps s.weights s.beta = some r) :
    RowsIdx W r.1 := by
  simp only [sideRust, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨fw, -, tb, -, kn, -, rfl⟩ := h
  exact rowsIdxOk_foldl_sideStep _ (fun sb hsb => hb sb.2 (List.of_mem_zip hsb).2) (forms, 0) hf

/-- The side loop keeps `RowsIdx` when every side's blocks are `BlocksIdx`. -/
theorem sidesRun_rowsIdx {W : ℕ → ℕ} {tables : List TableRust} {point treeValues : List E} :
    ∀ (ss : List SideP) (k : ℕ) (forms : List (List Form)) (totals : List E) (r : List (List Form) × List E),
      (∀ s ∈ ss, BlocksIdx W s.blocks) → RowsIdx W forms →
      sidesRun tables point treeValues ss k forms totals = some r → RowsIdx W r.1
  | [], _, forms, _, r, _, hf, h => by
    rw [sidesRun_nil, Option.some.injEq] at h
    subst h
    exact hf
  | s :: ss, k, forms, totals, r, hb, hf, h => by
    rw [sidesRun_cons, Option.bind_eq_some_iff] at h
    obtain ⟨r1, h1, h2⟩ := h
    exact sidesRun_rowsIdx ss _ _ _ r (fun s' hs' => hb s' (List.mem_cons_of_mem _ hs'))
      (sideRust_rowsIdx hf (hb s (List.mem_cons_self ..)) h1) h2

/-- **The returned forms are `RowsIdx`** when the three sides' blocks are `BlocksIdx`. -/
theorem formsRowsIdx {W : ℕ → ℕ} {l : LayoutRust} {bc : BytecodeRust} {t t' : TState} {bus : BusResultRust}
    (hb : BlocksIdx W l.push ∧ BlocksIdx W l.pull ∧ BlocksIdx W l.count)
    (h : (verifyBusBalanceRust l bc).run t = some (bus, t')) : RowsIdx W bus.forms := by
  obtain ⟨v, share, bp, h⟩ := vbb_fromFw h
  simp only [fromFw, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨pushF, -, pullF, -, r, hr, rfl⟩ := h
  refine sidesRun_rowsIdx _ _ _ _ r ?_ ?_ hr
  · intro s hs
    simp only [sidePs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    exacts [hb.1, hb.2.1, hb.2.2]
  · intro k hk f hf
    simp only [List.getElem_replicate, List.mem_replicate] at hf
    rw [hf.2]
    intro tm htm
    simp at htm

/-- `RowsIdx` at the bound `n` for every row: every monomial index below `n`. -/
theorem RowsIdx.lt {n : ℕ} {W : ℕ → ℕ} {forms : List (List Form)} (h : RowsIdx W forms) (hW : ∀ k, W k ≤ n) :
    ∀ fs ∈ forms, ∀ f ∈ fs, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < n := by
  intro fs hfs f hf tm htm k hk
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfs
  exact lt_of_lt_of_le (h j hj f hf tm htm k hk) (hW j)

/-- **`FormsIdxOk` from `BcBound`'s index bounds**: the returned forms' monomial indices are below `2^64`. -/
theorem formsIdx_of_idxBound {l : LayoutRust} {bc : BytecodeRust} {t t' : TState} {bus : BusResultRust}
    (hb : IdxBound l.push ∧ IdxBound l.pull ∧ IdxBound l.count)
    (h : (verifyBusBalanceRust l bc).run t = some (bus, t')) :
    ∀ fs ∈ bus.forms, ∀ f ∈ fs, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < 2 ^ 64 :=
  (formsRowsIdx (W := fun _ => 2 ^ 64)
    ⟨fun b hb' c hc => hb.1 b hb' c hc, fun b hb' c hc => hb.2.1 b hb' c hc, fun b hb' c hc => hb.2.2 b hb' c hc⟩
    h).lt fun _ => le_refl _

/-- `build_layout`'s tables are `tablesRust`. -/
private theorem built_tables {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    (h : buildLayoutRust len lm rows = some l) : l.tables = tablesRust := by
  unfold buildLayoutRust at h
  cases hs : log2StrictRust (BitVec.ofNat 64 len) with
  | none => rw [hs] at h; cases h
  | some logLength =>
    rw [hs] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hc
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ps, -, rfl⟩ := h
    rfl

/-- **On a `build_layout` result, row `k`'s forms read only table `k`'s columns.** -/
theorem formsRowsIdx_of_built {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust}
    {bc : BytecodeRust} {t t' : TState} {bus : BusResultRust} (hl : buildLayoutRust len lm rows = some l)
    (h : (verifyBusBalanceRust l bc).run t = some (bus, t')) :
    RowsIdx (fun k => (l.tables.getD k default).width) bus.forms := by
  have hi := Layout.FormIdxGlue.buildLayoutRust_idxOk hl
  exact formsRowsIdx ⟨fun b hb => hi b (by simp [hb]), fun b hb => hi b (by simp [hb]),
    fun b hb => hi b (by simp [hb])⟩ h

/-- Every table's width is below `2^64`. -/
private theorem width_lt (k : ℕ) : (tablesRust.getD k default).width < 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : tablesRust[k]? with
  | none => exact (by decide : (default : TableRust).width < 2 ^ 64)
  | some t => exact (by decide +kernel : ∀ t ∈ tablesRust, t.width < 2 ^ 64) t (List.mem_of_getElem? h)

/-- **`FormsIdxOk`**: `verify_bus_balance`'s mirror, on a `build_layout` result, returns forms whose monomial
    indices are below `2^64`. -/
theorem formsIdxOk (len : ℕ) (lm : BitVec 64) (rows : List (BitVec 64)) (l : LayoutRust) (bc : BytecodeRust)
    (bus : BusResultRust) (t t' : TState) (hl : buildLayoutRust len lm rows = some l)
    (h : (verifyBusBalanceRust l bc).run t = some (bus, t')) :
    ∀ fs ∈ bus.forms, ∀ f ∈ fs, ∀ tm ∈ f.terms, ∀ k ∈ tm.1, k < 2 ^ 64 :=
  (formsRowsIdx_of_built hl h).lt fun k => by rw [built_tables hl]; exact (width_lt k).le

/-- **`table_sumcheck`'s `Bounds` at `walk`'s call**, from the heights' bound. -/
theorem bounds_of_built {len : ℕ} {lm : BitVec 64} {rows : List (BitVec 64)} {l : LayoutRust} {bc : BytecodeRust}
    {bus : BusResultRust} {t t' : TState} (hl : buildLayoutRust len lm rows = some l)
    (h : (verifyBusBalanceRust l bc).run t = some (bus, t')) (hh : ∀ x ∈ l.tableLogHeights, x < 2 ^ 64) :
    TableSumcheckW.Bounds l.tableLogHeights bus.forms :=
  ⟨hh, formsIdxOk len lm rows l bc bus t t' hl h⟩

end Rv64mc.Proof.Bus.BusBalW

/-- info: 'Rv64mc.Proof.Bus.BusBalW.formsIdx_of_idxBound' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.formsIdx_of_idxBound

/-- info: 'Rv64mc.Proof.Bus.BusBalW.formsIdxOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.formsIdxOk

/-- info: 'Rv64mc.Proof.Bus.BusBalW.bounds_of_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.bounds_of_built
