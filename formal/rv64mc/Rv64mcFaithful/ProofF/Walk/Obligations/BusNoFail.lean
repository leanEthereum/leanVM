/-
  Rv64mcFaithful.ProofF.Walk.Obligations.BusNoFail

  **B's Rust-only obligations, closed** (`Bus/Obligations/Defs.lean`): on a layout `build_layout` made and a bytecode
  `Bytecode::new` made, `verify_bus_balance` does not panic from a transcript with no ground, and the facts
  `table_sumcheck` and `Bytecode::evaluate` need hold. A `BoolVerdict` fact only: it imports no completeness module
  (`Rv64mc/Model/Complete`); the sumcheck's `Returns` fact and the push side's depth are `LayoutColumns.lean`'s, the
  steps that leave no ground `Ground.lean`'s.

  * `layoutBlocks`: `busBlocksRust` makes every block from a table of `tablesRust`, whose opcodes, flushes, count
    columns and paddings `tables_core` decides.
  * `formsIndex`: `add_scaled` takes its monomials from its two forms (`idx_addScaled`), so a side's block loop keeps
    every form of table `k` on table `k`'s columns (`formsIdx_side`).
  * `evaluateNew`: a block is a chunk of at most `min(2^14, len)` words, and a member's position is an index into its
    chunk (`blockMembers_pos`, through `pairsOf_groupByWord`).
  * `not_vbbFail`, `vbbNoFail`: every transcript call after the push side's grind follows a `sample` or another call
    that leaves no ground (the GKR's layers end with `samples`, `gkrLoop_spec`); the point is as long as the push
    side's depth, which bounds both logs and every block's height (every table pushes, so every pull and count
    block's height is a push block's, `le_pushDepth`); `eq_above` never fails; the framework has three rows against
    three fingerprints; a push or pull block has at most `16` coordinates against the `16` weights and a count block
    one against `[1]`; three tree values.
  * `returns_busShape`: `verify_bus_balance`'s result has three totals and a row of three forms per table.

  ## Main results

  * `layoutBlocks`, `formsIndex`, `evaluateNew`, `not_vbbFail`, `vbbNoFail`, `returns_busShape`
-/

import Rv64mcFaithful.ProofF.Bus.Obligations.Defs
import Rv64mcFaithful.ProofF.Walk.Obligations.Ground
import Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns

namespace Rv64mc.ProofF.Walk.Obligations.NoFail

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared

/-! ## The tables' blocks -/

/-- **The tables' flushes, over `tablesRust`**: each table's opcode indexes it, its push and pull tuples have at most
`16` coordinates, every coordinate and count column reads a column below its width, its padding is as long as its
width. -/
theorem tables_core : ∀ t ∈ Model.tablesRust, t.opcode < 6 ∧
    (Model.tablesRust.getD t.opcode default).width = t.width ∧
    (∀ fs ∈ t.flushes.push ++ t.flushes.pull, fs.length ≤ 16 ∧ ∀ f ∈ fs, ∀ tm ∈ f.terms, ∀ i ∈ tm.1, i < t.width) ∧
    (∀ c ∈ t.countColumns, c < t.width) ∧ t.padding.length = t.width := by
  decide +kernel

/-- **Every table pushes.** -/
theorem tables_pushes : ∀ t ∈ Model.tablesRust, t.flushes.push ≠ [] := by
  decide +kernel

/-- Every monomial index of a form is below `w`. -/
def IdxBelow (w : Nat) (f : Form) : Prop := ∀ tm ∈ f.terms, ∀ i ∈ tm.1, i < w

/-- **A block of a layout `build_layout` made**: its owner below `6`, at most `cap` coordinates, each reading a
column below its owner's width, and a push block of the same height. -/
def BlockOk (push : List BusBlock) (cap : Nat) (b : BusBlock) : Prop :=
  b.owner < 6 ∧ b.coordinates.length ≤ cap ∧ (∀ f ∈ b.coordinates,
    IdxBelow (Model.tablesRust.getD b.owner default).width f) ∧ ∃ b' ∈ push, b'.logRows = b.logRows

/-- A table's block at its height and rows. -/
def blk (x : (Model.TableRust × Nat) × BitVec 64) (cs : List Form) : BusBlock := ⟨x.1.2, x.2.toNat, cs, x.1.1.opcode⟩

theorem blocks_ok (H : List Nat) (R : List (BitVec 64)) :
    (∀ b ∈ (Model.busBlocksRust Model.tablesRust H R).1 ++ (Model.busBlocksRust Model.tablesRust H R).2.1,
      BlockOk (Model.busBlocksRust Model.tablesRust H R).1 16 b) ∧
    ∀ b ∈ (Model.busBlocksRust Model.tablesRust H R).2.2,
      BlockOk (Model.busBlocksRust Model.tablesRust H R).1 1 b := by
  unfold Model.busBlocksRust
  rw [Model.foldl_blocks]
  simp only [List.nil_append]
  have hpush : ∀ x ∈ (Model.tablesRust.zip H).zip R, ∃ b' ∈ (((Model.tablesRust.zip H).zip R).flatMap fun x =>
      x.1.1.flushes.push.map (blk x)), b'.logRows = x.1.2 := by
    intro x hx
    have ht := (List.of_mem_zip (List.of_mem_zip hx).1).1
    obtain ⟨cs, hcs⟩ := List.exists_mem_of_ne_nil _ (tables_pushes _ ht)
    exact ⟨_, List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨cs, hcs, rfl⟩⟩, rfl⟩
  constructor
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨x, hx, hb⟩ := List.mem_flatMap.1 hb <;>
      obtain ⟨cs, hcs, rfl⟩ := List.mem_map.1 hb <;>
      obtain ⟨h6, hw, hf, -⟩ := tables_core _ (List.of_mem_zip (List.of_mem_zip hx).1).1 <;>
      obtain ⟨hl, hi⟩ := hf cs (by simp [hcs]) <;>
      exact ⟨h6, hl, fun f hf' tm htm i hi' => hw ▸ hi f hf' tm htm i hi', hpush x hx⟩
  · intro b hb
    obtain ⟨x, hx, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨h6, hw, -, hcc, -⟩ := tables_core _ (List.of_mem_zip (List.of_mem_zip hx).1).1
    refine ⟨h6, by simp, ?_, hpush x hx⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, IdxBelow, Model.colRust]
    simp only [hw]
    exact hcc c hc

/-- **The blocks and tables of a layout `build_layout` made.** -/
theorem built_blocks {len : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust len lm rows = some l) : l.tables = Model.tablesRust ∧
    (∀ b ∈ l.push ++ l.pull, BlockOk l.push 16 b) ∧ ∀ b ∈ l.count, BlockOk l.push 1 b := by
  obtain ⟨logLength, ps, -, -, rfl⟩ := Layout.buildLayoutRust_open h
  exact ⟨rfl, blocks_ok _ _⟩

/-- **`LayoutBlocksObligation`**: a layout `build_layout` made has well-placed blocks. -/
theorem layoutBlocks : Bus.Obligations.LayoutBlocksObligation := by
  intro len lm rows l _ h
  obtain ⟨ht, hpp, hc⟩ := built_blocks h
  refine ⟨fun b hb => ?_, fun t htm => ?_⟩
  · have hb' : BlockOk l.push 16 b := by
      rcases List.mem_append.1 hb with hb | hb
      · exact hpp b hb
      · obtain ⟨h1, h2, h3, h4⟩ := hc b hb; exact ⟨h1, by omega, h3, h4⟩
    rw [ht]
    exact ⟨hb'.1, hb'.2.2.1⟩
  · rw [ht] at htm
    exact (tables_core t htm).2.2.2.2

/-! ## The forms' indices -/

theorem idx_addTerm {w : Nat} {terms : List (List Nat × E)} {m : List Nat} {c : E}
    (ht : ∀ tm ∈ terms, ∀ i ∈ tm.1, i < w) (hm : ∀ i ∈ m, i < w) :
    ∀ tm ∈ Model.addTermRust terms m c, ∀ i ∈ tm.1, i < w := by
  intro tm htm
  have hins : ∀ {k}, tm ∈ terms.insertIdx k (m, c) → tm = (m, c) ∨ tm ∈ terms := fun {k} h => by
    by_cases hk : k ≤ terms.length
    · exact (List.mem_insertIdx hk).mp h
    · rw [List.insertIdx_of_length_lt (by omega)] at h
      exact Or.inr h
  unfold Model.addTermRust at htm
  generalize Model.partitionPointRust terms _ = idx at htm
  dsimp only at htm
  cases heq : terms[idx]? with
  | none =>
    rw [heq] at htm
    rcases hins htm with rfl | h
    · exact hm
    · exact ht tm h
  | some p =>
    obtain ⟨m', c'⟩ := p
    rw [heq] at htm
    dsimp only at htm
    split_ifs at htm
    · rcases List.mem_or_eq_of_mem_set htm with h | rfl
      · exact ht tm h
      · exact ht (m', c') (List.mem_of_getElem? heq)
    · rcases hins htm with rfl | h
      · exact hm
      · exact ht tm h

theorem idx_addScaled {w : Nat} {f g : Form} (hf : IdxBelow w f) (hg : IdxBelow w g) (c : E) :
    IdxBelow w (Model.addScaledRust f g c) := by
  unfold Model.addScaledRust IdxBelow
  simp only
  suffices ∀ (gs : List (List Nat × E)) (acc : List (List Nat × E)), (∀ tm ∈ gs, ∀ i ∈ tm.1, i < w) →
      (∀ tm ∈ acc, ∀ i ∈ tm.1, i < w) →
      ∀ tm ∈ gs.foldl (fun terms t => Model.addTermRust terms t.1 (c * t.2)) acc, ∀ i ∈ tm.1, i < w from
    this _ _ hg hf
  intro gs
  induction gs with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    intro acc hx hacc
    exact ih _ (fun tm h => hx tm (List.mem_cons_of_mem _ h))
      (idx_addTerm hacc (hx x (List.mem_cons_self ..)))

theorem idx_blockForm {w : Nat} {b : BusBlock} (hb : ∀ f ∈ b.coordinates, IdxBelow w f) (sw : List E) (beta : E) :
    IdxBelow w (Model.blockFormRust b sw beta) := by
  unfold Model.blockFormRust
  suffices ∀ (cs : List (Form × Nat)) (acc : Form), (∀ x ∈ cs, IdxBelow w x.1) → IdxBelow w acc →
      IdxBelow w (cs.foldl (fun form x => Model.addScaledRust form x.1 (sw.getD x.2 0)) acc) from
    this _ _ (fun x hx => hb x.1 (List.fst_mem_of_mem_zipIdx hx))
      (by simp [IdxBelow, Model.constantRust])
  intro cs
  induction cs with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    intro acc hx hacc
    exact ih _ (fun y h => hx y (List.mem_cons_of_mem _ h)) (idx_addScaled hacc (hx x (List.mem_cons_self ..)) _)

/-- **Table `k`'s forms read columns below its width.** -/
def FormsIdx (forms : List (List Form)) : Prop :=
  ∀ k (h : k < forms.length), ∀ f ∈ forms[k], IdxBelow (Model.tablesRust.getD k default).width f

theorem formsIdx_side {point treeValues : List E} {forms : List (List Form)}
    {side : Nat} {blocks : List BusBlock} {sl : Model.BusLayoutRust} {fps sw : List E} {beta : E}
    {r : List (List Form) × E}
    (h : Model.sideRust Model.tablesRust point treeValues forms side blocks sl fps sw beta = some r)
    (hb : ∀ b ∈ blocks, ∀ f ∈ b.coordinates, IdxBelow (Model.tablesRust.getD b.owner default).width f)
    (hs : FormsIdx forms) : FormsIdx r.1 := by
  simp only [Model.sideRust, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨sel, -, _, -, _, -, rfl⟩ := h
  simp only
  suffices ∀ (xs : List (E × BusBlock)) (acc : List (List Form) × E), (∀ x ∈ xs, x.2 ∈ blocks) →
      FormsIdx acc.1 → FormsIdx (xs.foldl (Model.sideStepRust Model.tablesRust point side sw beta) acc).1 from
    this _ _ (fun x hx => (List.of_mem_zip hx).2) hs
  intro xs
  induction xs with
  | nil => exact fun _ _ h => h
  | cons x xs ih =>
    intro acc hx hacc
    refine ih _ (fun y h => hx y (List.mem_cons_of_mem _ h)) ?_
    have hxb := hb x.2 (hx x (List.mem_cons_self ..))
    intro k hk f hf
    simp only [Model.sideStepRust, List.length_modify] at hk hf
    rw [List.getElem_modify] at hf
    split at hf
    · rename_i hok
      subst hok
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hf
      rw [List.getElem_modify]
      split
      · exact idx_addScaled (hacc _ hk _ (List.getElem_mem _)) (idx_blockForm hxb _ _) _
      · exact hacc _ hk _ (List.getElem_mem _)
    · exact hacc k hk f hf

/-- Forms a row of three per table, six tables. -/
def Shaped (forms : List (List Form)) : Prop := forms.length = 6 ∧ ∀ row ∈ forms, row.length = 3

theorem shaped_modify {forms : List (List Form)} (h : Shaped forms) (i j : Nat) (f : Form → Form) :
    Shaped (forms.modify i fun row => row.modify j f) := by
  refine ⟨by simp [h.1], fun row hr => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
  rw [List.getElem_modify]
  split
  · simp [h.2 _ (List.getElem_mem _)]
  · exact h.2 _ (List.getElem_mem _)

theorem shaped_side {tables : List Model.TableRust} {point treeValues : List E} {forms : List (List Form)}
    {side : Nat} {blocks : List BusBlock} {sl : Model.BusLayoutRust} {fps sw : List E} {beta : E}
    {r : List (List Form) × E} (h : Model.sideRust tables point treeValues forms side blocks sl fps sw beta = some r)
    (hs : Shaped forms) : Shaped r.1 := by
  simp only [Model.sideRust, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, rfl⟩ := h
  simp only
  suffices ∀ (xs : List (E × BusBlock)) (acc : List (List Form) × E), Shaped acc.1 →
      Shaped (xs.foldl (Model.sideStepRust tables point side sw beta) acc).1 from this _ _ hs
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun acc h => ih _ (shaped_modify h _ _ _)

/-- **`verify_bus_balance`'s result has three totals and a row of three forms per table.** -/
theorem returns_busShape {l : Model.LayoutRust} (hl : l.tables = Model.tablesRust) (bc : Model.BytecodeRust) :
    Model.Returns (Model.verifyBusBalanceRust l bc) fun bus =>
      bus.totals.length = 3 ∧ bus.forms.length = 6 ∧ ∀ row ∈ bus.forms, row.length = 3 := by
  unfold Model.verifyBusBalanceRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun x => ?_
  obtain ⟨cr, pt, tv⟩ := x
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun x => ?_
  obtain ⟨sp, cl⟩ := x
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  have h0 : Shaped (List.replicate l.tables.length (List.replicate 3 ({} : Form))) := by
    rw [hl]; exact ⟨rfl, fun row hr => by rw [List.eq_of_mem_replicate hr]; rfl⟩
  intro t r t' h
  obtain ⟨x1, t1, h1, h⟩ := bind_some_inv h
  obtain ⟨x2, t2, h2, h⟩ := bind_some_inv h
  obtain ⟨x3, t3, h3, h⟩ := bind_some_inv h
  have s3 := shaped_side (ofOption_eq h3) (shaped_side (ofOption_eq h2) (shaped_side (ofOption_eq h1) h0))
  obtain ⟨f3, t2⟩ := x3
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact ⟨rfl, s3⟩

/-- **A property of `verify_bus_balance`'s forms** that its initial forms have and every side keeps. -/
theorem returns_forms {l : Model.LayoutRust} (bc : Model.BytecodeRust) (P : List (List Form) → Prop)
    (h0 : P (List.replicate l.tables.length (List.replicate 3 ({} : Form))))
    (hside : ∀ (point tv : List E) forms side blocks sl fps sw beta r,
      blocks = l.push ∨ blocks = l.pull ∨ blocks = l.count →
      Model.sideRust l.tables point tv forms side blocks sl fps sw beta = some r → P forms → P r.1) :
    Model.Returns (Model.verifyBusBalanceRust l bc) fun bus => P bus.forms := by
  unfold Model.verifyBusBalanceRust
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun x => ?_
  obtain ⟨cr, pt, tv⟩ := x
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => Model.Returns.bindAll fun x => ?_
  obtain ⟨sp, cl⟩ := x
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bindAll fun _ => Model.Returns.bindAll fun _ => ?_
  intro t r t' h
  obtain ⟨x1, t1, h1, h⟩ := bind_some_inv h
  obtain ⟨x2, t2, h2, h⟩ := bind_some_inv h
  obtain ⟨x3, t3, h3, h⟩ := bind_some_inv h
  have s3 := hside _ _ _ _ _ _ _ _ _ _ (by simp) (ofOption_eq h3) (hside _ _ _ _ _ _ _ _ _ _ (by simp)
    (ofOption_eq h2) (hside _ _ _ _ _ _ _ _ _ _ (by simp) (ofOption_eq h1) h0))
  obtain ⟨f3, t2⟩ := x3
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact s3

/-- **`FormsIndexObligation`**: every monomial index of table `k`'s forms is below its width. -/
theorem formsIndex : Bus.Obligations.FormsIndexObligation := by
  intro len lm rows l bc t t' r _ hb hr
  obtain ⟨ht, hpp, hc⟩ := built_blocks hb
  have hok : ∀ b ∈ l.push ++ l.pull ++ l.count, ∀ f ∈ b.coordinates,
      IdxBelow (Model.tablesRust.getD b.owner default).width f := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact (hpp b hb).2.2.1
    · exact (hc b hb).2.2.1
  have := returns_forms (l := l) bc FormsIdx (by
      intro k hk f hf
      simp only [List.getElem_replicate] at hf
      rw [List.eq_of_mem_replicate hf]
      simp [IdxBelow])
    (fun point tv forms side blocks sl fps sw beta r hbl hs hf => by
      rw [ht] at hs
      refine formsIdx_side hs (fun b hb' => hok b ?_) hf
      rcases hbl with rfl | rfl | rfl <;> simp [hb']) t r t' hr
  intro k hk f hf tm htm i hi
  rw [ht] at *
  exact this k hk f hf tm htm i hi

/-! ## `Bytecode::evaluate` on a bytecode `Bytecode::new` made -/

theorem chunksW_le {α : Type} (S : Nat) : ∀ (n : Nat) (l : List α), l.length ≤ n →
    ∀ ch ∈ Model.chunksW S l, ch.length ≤ S ∧ ch.length ≤ l.length
  | 0, l, hl, ch, hch => by
    rw [List.length_eq_zero_iff.1 (show l.length = 0 by omega), Model.chunksW] at hch
    simp at hch
  | n + 1, l, hl, ch, hch => by
    rw [Model.chunksW] at hch
    split at hch
    · simp at hch
    · rename_i h
      rcases List.mem_cons.1 hch with rfl | hch
      · simp
      · have hne : l.length ≠ 0 := fun e => h (Or.inl (List.length_eq_zero_iff.1 e))
        have hS : S ≠ 0 := fun e => h (Or.inr e)
        have := chunksW_le S n (l.drop S) (by simp; omega) ch hch
        simp only [List.length_drop] at this
        omega

/-- **A position of a block's member is below the block's length.** -/
theorem blockMembers_pos {c : List (BitVec 64)} {mb : BitVec 64 × List (BitVec 16)}
    (hmb : mb ∈ Model.blockMembersRust c) {i : BitVec 16} (hi : i ∈ mb.2) : i.toNat < c.length := by
  have h1 : (mb.1, i) ∈ Model.pairsOf (Model.blockMembersRust c) :=
    List.mem_flatMap.2 ⟨mb, hmb, List.mem_map.2 ⟨i, hi, rfl⟩⟩
  have h2 := ((Model.pairsOf_groupByWord c).subset
    ((Model.pairsOf_perm (Model.blockMembersRust_perm c)).subset h1))
  simp only [Model.wordPairs, List.mem_map, List.mem_filter, Prod.mk.injEq] at h2
  obtain ⟨⟨w, k⟩, ⟨hk, -⟩, -, rfl⟩ := h2
  have := List.snd_lt_of_mem_zipIdx hk
  rw [BitVec.toNat_ofNat]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by simpa using this)

/-- **`EvaluateNewObligation`**: a bytecode `Bytecode::new` made has no position past its low table. -/
theorem evaluateNew : Bus.Obligations.EvaluateNewObligation := by
  rintro words bc pt hn ⟨⟨h64, hlen⟩, blk, hblk, mb, hmb, i, hi, hge⟩
  unfold Model.newRust at hn
  split at hn
  · simp only [Option.some.injEq] at hn
    subst hn
    simp only at hlen hblk
    obtain ⟨ch, hch, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take hblk)
    have hp := blockMembers_pos hmb hi
    have hc := chunksW_le _ _ words le_rfl ch hch
    unfold Bytecode.Evaluate.lowLog Model.blockLog at hge
    rcases Nat.le_total pt.length 14 with h | h
    · rw [min_eq_left h] at hge; omega
    · rw [min_eq_right h] at hge; simp only [Model.blockLog] at hc; omega
  · cases hn

/-! ## The GKR -/

/-- **A GKR layer**: its point gains `step` coordinates, three values, no ground left. -/
theorem gkrStep_spec {layer : Nat} {values point : List E} {r : List E × List E} {t t' : Model.TState}
    (h : (Model.gkrStepRust layer values point).run t = some (r, t')) :
    r.2.length = point.length + (if layer % 2 = 1 then 1 else 2) ∧ r.1.length = 3 ∧ Ground0 t' := by
  unfold Model.gkrStepRust at h
  obtain ⟨_, t1, -, h⟩ := bind_some_inv h
  obtain ⟨_, t2, -, h⟩ := bind_some_inv h
  obtain ⟨xc, t3, h3, h⟩ := bind_some_inv h
  obtain ⟨x, c⟩ := xc
  obtain ⟨_, t4, -, h⟩ := bind_some_inv h
  obtain ⟨_, t5, -, h⟩ := bind_some_inv h
  obtain ⟨_, t6, -, h⟩ := bind_some_inv h
  obtain ⟨_, t7, -, h⟩ := bind_some_inv h
  obtain ⟨_, t8, -, h⟩ := bind_some_inv h
  obtain ⟨y, t9, h9, h⟩ := bind_some_inv h
  obtain ⟨vs, t10, h10, h⟩ := bind_some_inv h
  simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hx := Layout.returns_sumcheck _ _ _ _ _ _ h3
  have hy := Model.Returns.samples _ _ _ _ h9
  have hv := Layout.mapM_length (ofOption_eq h10)
  refine ⟨?_, by simpa using hv, ?_⟩
  · simp only [List.length_append, hy, hx, List.length_map]
    split <;> omega
  · rw [ofOption_state h10]
    split at h9
    · exact samples_succ_ground0 (n := 0) h9
    · exact samples_succ_ground0 (n := 1) h9

theorem grind2 : Model.grindingBitsRust (BitVec.ofNat 128 (3 - 1)) = 0 := by decide

/-- **A GKR layer does not panic**, from any transcript. -/
theorem not_gkrStepFail {layer : Nat} {values point : List E} {t : Model.TState} :
    ¬ Bus.VerifyBusBalance.gkrStepFail layer values point t := by
  unfold Bus.VerifyBusBalance.gkrStepFail
  simp only [grind2]
  rintro (h | ⟨_, t1, -, _, t2, h2, h⟩)
  · exact h.1 rfl
  have g2 : Ground0 t2 := sample_ground0 h2
  rcases h with h | ⟨xc, t3, h3, h⟩
  · exact not_sumcheckFail g2 h
  have g3 := sumcheck_ground0 g2 h3
  rcases h with h | ⟨c0, t4, h4, h⟩
  · exact not_nextScalarsFail g3 h
  have g4 := nextScalars_ground0 g3 h4
  rcases h with h | ⟨c1, t5, h5, h⟩
  · exact not_nextScalarsFail g4 h
  have g5 := nextScalars_ground0 g4 h5
  rcases h with h | ⟨c2, t6, h6, h⟩
  · exact not_nextScalarsFail g5 h
  have g6 := nextScalars_ground0 g5 h6
  obtain ⟨_, t7, h7, h⟩ := h
  rw [keeps_whenChecked (keeps_require _) _ _ _ h7] at h
  exact not_grindFail g6 h

/-- **The GKR loop**: its point gains `layer` coordinates, three values stay three, no panic, and the ground
it leaves is none where it started with none. -/
theorem gkrLoop_spec : ∀ (layer : Nat) (values point : List E) (t : Model.TState),
    ¬ Bus.VerifyBusBalance.gkrLoopFail layer values point t ∧
    ∀ r t', (Model.gkrLoopRust layer values point).run t = some (r, t') →
      r.2.length = point.length + layer ∧ (values.length = 3 → r.1.length = 3) ∧ (Ground0 t → Ground0 t')
  | layer, values, point, t => by
    rw [Bus.VerifyBusBalance.gkrLoopFail, Model.gkrLoopRust]
    split
    · rename_i hl
      refine ⟨?_, fun r t' h => ?_⟩
      · rintro (h | ⟨vp, t1, h1, h⟩)
        · exact not_gkrStepFail h
        · exact (gkrLoop_spec _ vp.1 vp.2 t1).1 h
      · obtain ⟨vp, t1, h1, h⟩ := bind_some_inv h
        obtain ⟨hp, hv, hg⟩ := gkrStep_spec h1
        obtain ⟨v, p⟩ := vp
        obtain ⟨hp', hv', -⟩ := (gkrLoop_spec _ v p t1).2 r t' h
        have hg' := ((gkrLoop_spec _ v p t1).2 r t' h).2.2 hg
        simp only at hp hp' hv
        refine ⟨?_, fun _ => hv' hv, fun _ => hg'⟩
        split at hp <;> split at hp' <;> omega
    · refine ⟨id, fun r t' h => ?_⟩
      simp only [StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp; omega, id, id⟩
termination_by layer => layer
decreasing_by all_goals (split <;> omega)

/-! ## A side -/

/-- **A bus layout's framework has a placement per framework row.** -/
theorem busLayout_framework (fw : List Nat) (bs : List BusBlock) :
    (Model.busLayoutRust fw bs).framework.length = fw.length := by
  simp only [Model.busLayoutRust, List.length_take, List.length_map, List.length_zip,
    Model.stackOffsetsRust_length, List.length_append]
  omega

theorem eqAbove_isSome (p : Model.PlacementRust) (point : List E) : (p.eqAbove point).isSome := by
  simp [Model.PlacementRust.eqAbove, Model.eqEvalRust, Model.selectorPointRust]

/-- **A side does not panic**: the forms a row of three per table, at most `16` coordinates per block against the
side's weights, every block's height at most the point's length, its coordinates on its owner's columns, the
framework's selectors as many as its fingerprints, three tree values. -/
theorem not_sideFail {point treeValues : List E} {forms : List (List Form)} {side : Nat} {blocks : List BusBlock}
    {sl : Model.BusLayoutRust} {fps sw : List E} {beta : E} (hs : Shaped forms) (hside : side ≤ 2)
    (htv : treeValues.length = 3) (hfl : sl.framework.length = fps.length)
    (hb : ∀ b ∈ blocks, b.owner < 6 ∧ b.coordinates.length ≤ sw.length ∧ b.logRows ≤ point.length ∧
      ∀ f ∈ b.coordinates, IdxBelow (Model.tablesRust.getD b.owner default).width f) :
    ¬ Bus.VerifyBusBalance.sideFail Model.tablesRust point treeValues forms side blocks sl fps sw beta := by
  rintro (⟨p, -, hp⟩ | ⟨p, -, hp⟩ | ⟨fsel, hf, hd⟩ | ⟨b, hbm, h⟩ | h)
  · simpa [hp] using eqAbove_isSome p point
  · simpa [hp] using eqAbove_isSome p point
  · have := Layout.mapM_length hf
    simp [Model.dotRust, this, hfl] at hd
  · obtain ⟨h6, hc, hl, hi⟩ := hb b (List.mem_of_mem_take hbm)
    have hrow : (forms.getD b.owner []).length = 3 := by
      rw [List.getD_eq_getElem _ _ (by rw [hs.1]; exact h6)]
      exact hs.2 _ (List.getElem_mem _)
    have hT : Model.tablesRust.length = 6 := rfl
    rcases h with h | h | h | h | h | ⟨tm, htm, i, hi', hle⟩
    · rw [hs.1] at h; omega
    · omega
    · omega
    · omega
    · omega
    · have := idx_blockForm hi sw beta tm htm i hi'
      have hmem : Model.tablesRust.getD b.owner default ∈ Model.tablesRust := by
        rw [List.getD_eq_getElem _ _ (by rw [hT]; exact h6)]
        exact List.getElem_mem _
      rw [(tables_core _ hmem).2.2.2.2] at hle
      omega
  · omega

/-! ## `verify_bus_balance` -/

theorem framework_some {weights memory : List E} (hw : weights.length = 16) (mi bi share pc mc bcnt : E) :
    ∃ fs, Model.frameworkRust weights memory mi bi share pc mc bcnt = some fs ∧ fs.length = 3 := by
  simp [Model.frameworkRust, Model.dotRust, hw]

/-- **A block of a built layout fits a side** whose weights are at least `cap` long, at a point of the push
depth's length. -/
theorem block_fits {l : Model.LayoutRust} {cap : Nat} {sw point : List E} {b : BusBlock}
    (hb : BlockOk l.push cap b) (hsw : cap ≤ sw.length)
    (hd : ∀ b' ∈ l.push, b'.logRows ≤ point.length) :
    b.owner < 6 ∧ b.coordinates.length ≤ sw.length ∧ b.logRows ≤ point.length ∧
      ∀ f ∈ b.coordinates, IdxBelow (Model.tablesRust.getD b.owner default).width f := by
  obtain ⟨h6, hc, hi, b', hb', hl⟩ := hb
  exact ⟨h6, by omega, hl ▸ hd b' hb', hi⟩

/-- **`verify_bus_balance` does not panic** on a layout `build_layout` made, a bytecode `Bytecode::new` made, and a
transcript with no ground. -/
theorem not_vbbFail {len : Nat} {lm : BitVec 64} {rows words : List (BitVec 64)} {l : Model.LayoutRust}
    {bc : Model.BytecodeRust} {t : Model.TState} (hrows : rows.length = 6)
    (hb : Model.buildLayoutRust len lm rows = some l) (hn : Model.newRust words = some bc) (hg : Ground0 t) :
    ¬ Bus.VerifyBusBalance.VerifyBusBalanceFail l bc t := by
  obtain ⟨ht, hpp, hc⟩ := built_blocks hb
  have hd := Layout.le_pushDepth hb hrows
  unfold Bus.VerifyBusBalance.VerifyBusBalanceFail
  rintro ⟨-, h⟩
  rcases h with h | ⟨_, t1, -, w, t2, h2, beta, t3, h3, h⟩
  · exact not_grindFail hg h
  have hw : w.length = 16 := Model.Returns.samples _ _ _ _ h2
  have g3 := sample_ground0 h3
  rcases h with h | ⟨sh, t4, h4, h⟩
  · exact not_nextScalarFail g3 h
  have g4 := nextScalar_ground0 h4
  rcases h with h | ⟨cnt, t5, h5, h⟩
  · exact not_nextScalarFail g4 h
  have g5 := nextScalar_ground0 h5
  have hgk := gkrLoop_spec (Model.busLayoutRust [0, l.logMemory, l.logBytecode] l.push).depth [sh, sh, cnt] [] t5
  rcases h with h | ⟨vp, t6, h6, h⟩
  · exact hgk.1 h
  obtain ⟨hvp2, hvp1, hg6⟩ := hgk.2 _ _ h6
  have hv1 := hvp1 rfl
  have g6 := hg6 g5
  simp only [List.length_nil, Nat.zero_add] at hvp2
  obtain ⟨_, t7, h7, h⟩ := h
  rw [keeps_whenChecked (keeps_require _) _ _ _ h7] at h
  have hdm := hd l.logMemory (by simp)
  have hdb := hd l.logBytecode (by simp)
  rcases h with h | h | h | ⟨mem, t8, h8, h⟩
  · omega
  · omega
  · exact not_nextScalarsFail g6 h
  have g8 := nextScalars_ground0 g6 h8
  have hmem : mem.length = 2 := Model.Returns.nextScalars _ _ _ _ h8
  rcases h with h | ⟨mf, t9, h9, h⟩
  · exact not_nextScalarFail g8 h
  have g9 := nextScalar_ground0 h9
  rcases h with h | ⟨bf, t10, h10, h⟩
  · exact not_nextScalarFail g9 h
  have g10 := nextScalar_ground0 h10
  rcases h with h | h
  · omega
  rcases h with h | ⟨share, t11, h11, h⟩
  · exact not_nextScalarFail g10 h
  have g11 := nextScalar_ground0 h11
  rcases h with h | ⟨sc, t12, h12, h⟩
  · exact not_sumcheckFail g11 h
  have g12 : Ground0 t12 := sumcheck_ground0 g11 h12
  have hsc : sc.1.length = 4 := by simpa using Layout.returns_sumcheck _ _ _ _ _ _ h12
  rcases h with h | ⟨bv, t13, -, h⟩
  · exact not_nextScalarFail g12 h
  have hk : (Model.eqKernelRust sc.1).length = 16 := by
    rw [Model.eqKernelRust_eq _ (by omega), Model.eqKernel_length, hsc]; rfl
  rcases h with ⟨-, hd' | ⟨d, -, -, he⟩⟩ | ⟨_, t14, -, h⟩
  · simp [Model.dotRust, hk, hw] at hd'
  · exact evaluateNew words bc _ hn he
  obtain ⟨fp, hfp, hfpl⟩ := framework_some (memory := mem) hw
    (Model.indexMleRust (vp.2.take l.logMemory)) (Model.indexMleRust (vp.2.take l.logBytecode)) share
    (Model.gpowRust 0) 1 1
  obtain ⟨fq, hfq, hfql⟩ := framework_some (memory := mem) hw
    (Model.indexMleRust (vp.2.take l.logMemory)) (Model.indexMleRust (vp.2.take l.logBytecode)) share
    (Model.gpowRust ((1#64 <<< (l.logBytecode % 64)) - 1#64)) mf bf
  rcases h with h | h | ⟨fpush, fpull, h1, h2, h⟩
  · rw [hfp] at h; cases h
  · rw [hfq] at h; cases h
  rw [hfp, Option.some.injEq] at h1
  rw [hfq, Option.some.injEq] at h2
  subst h1 h2
  rw [ht] at h
  have hpd : ∀ b' ∈ l.push, b'.logRows ≤ vp.2.length := fun b' hb' =>
    hvp2 ▸ hd _ (List.mem_append_right _ (List.mem_map_of_mem hb'))
  have h0 : Shaped (List.replicate Model.tablesRust.length (List.replicate 3 ({} : Form))) :=
    ⟨rfl, fun row hr => by rw [List.eq_of_mem_replicate hr]; rfl⟩
  rcases h with h | ⟨r0, hr0, h⟩
  · refine not_sideFail h0 (by omega) hv1 (by rw [busLayout_framework, hfpl]; rfl) (fun b hb' => ?_) h
    exact block_fits (hpp b (List.mem_append_left _ hb')) (by omega) hpd
  have s0 := shaped_side hr0 h0
  rcases h with h | ⟨r1, hr1, h⟩
  · refine not_sideFail s0 (by omega) hv1 (by rw [busLayout_framework, hfql]; rfl) (fun b hb' => ?_) h
    exact block_fits (hpp b (List.mem_append_right _ hb')) (by omega) hpd
  · refine not_sideFail (shaped_side hr1 s0) (by omega) hv1 (by rw [busLayout_framework]; rfl)
      (fun b hb' => ?_) h
    exact block_fits (hc b hb') (by simp) hpd

/-- **`VbbNoFailObligation`**, from `not_vbbFail`. -/
theorem vbbNoFail : Bus.Obligations.VbbNoFailObligation :=
  fun _ _ _ _ _ _ _ hrows hb hn _ hg => not_vbbFail hrows hb hn hg

/-! ## Axioms -/

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.layoutBlocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms layoutBlocks

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.formsIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms formsIndex

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.evaluateNew' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evaluateNew

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.not_vbbFail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms not_vbbFail

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.vbbNoFail' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms vbbNoFail

/--
info: 'Rv64mc.ProofF.Walk.Obligations.NoFail.returns_busShape' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms returns_busShape

end Rv64mc.ProofF.Walk.Obligations.NoFail
