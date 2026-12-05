/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkModel

  **The Model's facts the side and block loops of `verify_bus_balance` use** (wave B2, parts B32 to B37): the forms'
  shape (`|tables|` rows of three) kept by the block steps (review N3: `AsForm`'s `blk_owner` and `blk_side` name the
  side's starting forms, the code tests the current ones), the side's arguments, the selectors' lengths, the
  placements within the point, and one side of `sidesTo`, `fcAt` and `spentTo`.

  ## Main definitions

  * `Shp`: `n` rows of three

  ## Main results

  * `shp_modify`, `shp_blocksTo`, `shp_blockStep`, `shp_fcAt`, `shp_capsTo`, `shp_sidesTo`: the shape kept
  * `blocksTo_shape`: N3, the forms after `j` blocks have the side's starting forms' shape
  * `sideArgs_blocks`, `sideArgs_layout`, `sideVals_lens`, `busLayout_tables_len`, `tsel_len`: the side's arguments
  * `busLayout_vars`: every placement's variables among the stacked sizes
  * `chkd_lens`: the lengths the bytecode checks leave
  * `blocksTo_succ`, `capsTo_succ`, `fcAt_succ`, `sidesTo_succ`, `spentTo_side`: one block and one side
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FailSplit
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BpKeep

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **`n` rows of three.** -/
def Shp {α : Type} (n : Nat) (xs : List (List α)) : Prop :=
  xs.length = n ∧ ∀ i (h : i < xs.length), xs[i].length = 3

theorem shp_modify {α : Type} {n : Nat} {xs : List (List α)} (h : Shp n xs) (o s : Nat) (f : α → α) :
    Shp n (xs.modify o fun row => row.modify s f) := by
  refine ⟨by rw [List.length_modify]; exact h.1, fun i hi => ?_⟩
  rw [List.length_modify] at hi
  rw [List.getElem_modify]
  split
  · rw [List.length_modify]; exact h.2 i hi
  · exact h.2 i hi

/-- A row's length through `getD`. -/
theorem Shp.row {α : Type} {n : Nat} {xs : List (List α)} (h : Shp n xs) {o : Nat} (ho : o < n) :
    (xs.getD o []).length = 3 := by
  rw [List.getD_eq_getElem _ _ (by rw [h.1]; exact ho)]
  exact h.2 o (by rw [h.1]; exact ho)

/-- One block step keeps the shape. -/
theorem shp_sideStep {n : Nat} {tables : List Model.TableRust} {point : List E} {side : Nat} {sw : List E} {sb : E}
    {acc : List (List Form) × E} (h : Shp n acc.1) (x : E × BusBlock) :
    Shp n (Model.sideStepRust tables point side sw sb acc x).1 := shp_modify h _ _ _

/-- **The block loop keeps the shape.** -/
theorem shp_fold {n : Nat} {tables : List Model.TableRust} {point : List E} {side : Nat} {sw : List E} {sb : E} :
    ∀ (xs : List (E × BusBlock)) (acc : List (List Form) × E), Shp n acc.1 →
      Shp n (xs.foldl (Model.sideStepRust tables point side sw sb) acc).1
  | [], _, h => h
  | x :: xs, _, h => shp_fold xs _ (shp_sideStep h x)

theorem shp_blocksTo {l : Model.LayoutRust} {pt : List E} {k : Nat} {sw : List E} {sb : E} {S : SideVals}
    {bl : List BusBlock} {f : List (List Form)} {n : Nat} (h : Shp n f) (j : Nat) :
    Shp n (blocksTo l pt k sw sb S bl f j).1 := shp_fold _ _ h

/-- **N3: the forms after `j` blocks have the side's starting forms' shape**: as many rows, and row `o` as long. -/
theorem blocksTo_shape {l : Model.LayoutRust} {pt : List E} {k : Nat} {sw : List E} {sb : E} {S : SideVals}
    {bl : List BusBlock} {f : List (List Form)} (h : Shp l.tables.length f) (j : Nat) (o : Nat) :
    (blocksTo l pt k sw sb S bl f j).1.length = f.length ∧
      ((blocksTo l pt k sw sb S bl f j).1.getD o []).length = (f.getD o []).length := by
  have h' := shp_blocksTo (l := l) (pt := pt) (k := k) (sw := sw) (sb := sb) (S := S) (bl := bl) h j
  refine ⟨h'.1.trans h.1.symm, ?_⟩
  by_cases ho : o < l.tables.length
  · rw [h'.row ho, h.row ho]
  · rw [List.getD_eq_default _ _ (by rw [h'.1]; omega), List.getD_eq_default _ _ (by rw [h.1]; omega)]

/-- **`blockStep` keeps the shape of both the forms and the capacities.** -/
theorem shp_blockStep {n side : Nat} {fc : List (List Form) × List (List Nat)} (h : Shp n fc.1 ∧ Shp n fc.2)
    (b : BusBlock) : Shp n (blockStep side fc b).1 ∧ Shp n (blockStep side fc b).2 :=
  ⟨shp_modify h.1 _ _ _, shp_modify h.2 _ _ _⟩

theorem shp_blockSteps {n side : Nat} :
    ∀ (bl : List BusBlock) (fc : List (List Form) × List (List Nat)), (Shp n fc.1 ∧ Shp n fc.2) →
      Shp n (bl.foldl (blockStep side) fc).1 ∧ Shp n (bl.foldl (blockStep side) fc).2
  | [], _, h => h
  | b :: bl, _, h => shp_blockSteps bl _ (shp_blockStep h b)

theorem shp_rep {α : Type} (n : Nat) (a : α) : Shp n (List.replicate n (List.replicate 3 a)) :=
  ⟨List.length_replicate, fun i hi => by simp⟩

/-- **`fcAt`'s forms and capacities have the tables' shape.** -/
theorem shp_fcAt (l : Model.LayoutRust) (k : Nat) :
    Shp l.tables.length (fcAt l k).1 ∧ Shp l.tables.length (fcAt l k).2 := by
  unfold fcAt
  generalize List.range k = r
  induction r using List.reverseRecOn with
  | nil => exact ⟨shp_rep _ _, shp_rep _ _⟩
  | append_singleton r s ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact shp_blockSteps _ _ ih

theorem shp_capsTo (l : Model.LayoutRust) (k j : Nat) : Shp l.tables.length (capsTo l k j) :=
  (shp_blockSteps _ _ (shp_fcAt l k)).2

/-- **`sidesTo`'s forms have the tables' shape**, and its totals are one a side. -/
theorem shp_sidesTo {l : Model.LayoutRust} {pt tv w : List E} {b : E} {fp0 fp1 : List E} :
    ∀ {k : Nat} {fs : List (List Form)} {ts : List E}, sidesTo l pt tv w b fp0 fp1 k = some (fs, ts) →
      Shp l.tables.length fs ∧ ts.length = k
  | 0, fs, ts, h => by
    simp only [sidesTo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨shp_rep _ _, rfl⟩
  | k + 1, fs, ts, h => by
    simp only [sidesTo] at h
    obtain ⟨⟨f, ts0⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨f', tot⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ih := shp_sidesTo h0
    refine ⟨?_, by simp [ih.2]⟩
    unfold Model.sideRust at h1
    obtain ⟨fsel, -, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨tsel, -, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨known, -, h1⟩ := Option.bind_eq_some_iff.1 h1
    simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h1
    rw [← h1.1]
    exact shp_fold _ _ ih.1

/-! ### The side's arguments -/

theorem sideArgs_blocks (l : Model.LayoutRust) (w : List E) (b : E) (fp0 fp1 : List E) (k : Nat) :
    (sideArgs l w b fp0 fp1 k).1 = sideBlocks l k := by
  rcases k with _ | _ | k <;> rfl

theorem sideArgs_layout (l : Model.LayoutRust) (w : List E) (b : E) (fp0 fp1 : List E) (k : Nat) :
    (sideArgs l w b fp0 fp1 k).2.1 = Model.busLayoutRust (if k < 2 then fwRows l else []) (sideBlocks l k) := by
  rcases k with _ | _ | k <;> rfl

theorem mapM_len {α β : Type} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp at h; subst h; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ys', h', h⟩ := Option.bind_eq_some_iff.1 h
    simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    simp [mapM_len f h']

/-- **The selectors' lengths are the placements'.** -/
theorem sideVals_lens {pt : List E} {L : Model.BusLayoutRust} {fp : List E} {sb : E} {S : SideVals}
    (h : sideVals pt L fp sb = some S) : S.fsel.length = L.framework.length ∧ S.tsel.length = L.tables.length := by
  unfold sideVals at h
  obtain ⟨fsel, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨tsel, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨known, -, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  exact ⟨mapM_len _ h1, mapM_len _ h2⟩

theorem busLayout_tables_len (fl : List Nat) (bl : List BusBlock) :
    (Model.busLayoutRust fl bl).tables.length = bl.length := by
  simp [Model.busLayoutRust, Model.stackOffsetsRust_length]

/-- **Side `k` has as many table selectors as blocks.** -/
theorem tsel_len {l : Model.LayoutRust} {w : List E} {b : E} {fp0 fp1 pt : List E} {k : Nat} {S : SideVals}
    (h : sideVals pt (sideArgs l w b fp0 fp1 k).2.1 (sideArgs l w b fp0 fp1 k).2.2.1
      (sideArgs l w b fp0 fp1 k).2.2.2.2 = some S) : S.tsel.length = (sideBlocks l k).length := by
  rw [(sideVals_lens h).2, sideArgs_layout, busLayout_tables_len]

/-- **Every placement's variables are among the stacked sizes.** -/
theorem busLayout_vars (fl : List Nat) (bl : List BusBlock) :
    ∀ pl ∈ (Model.busLayoutRust fl bl).framework ++ (Model.busLayoutRust fl bl).tables,
      pl.variableCount ∈ fl ++ bl.map (·.logRows) := by
  intro pl hpl
  have hm : pl ∈ ((fl ++ bl.map (·.logRows)).zip (Model.stackOffsetsRust (fl ++ bl.map (·.logRows))).1).map
      fun (p : Nat × BitVec 64) => (⟨p.1, p.2⟩ : Model.PlacementRust) := by
    simp only [Model.busLayoutRust, List.mem_append] at hpl
    rcases hpl with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h
  obtain ⟨⟨v, o⟩, hz, rfl⟩ := List.mem_map.1 hm
  exact (List.of_mem_zip hz).1

/-- **The lengths the bytecode checks leave**: three tree values, four slot coordinates, the point of the push depth
below 64. -/
theorem chkd_lens {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {V : Bcv} {tb : Model.TState}
    (hc : (chkdRun l bc).run t = some (V, tb)) :
    V.mid.tv.length = 3 ∧ V.slot.length = 4 ∧ V.mid.pt.length = busDepth l ∧ busDepth l < 64 := by
  unfold chkdRun at hc
  obtain ⟨V', t6, h6, h⟩ := bind_some_inv hc
  obtain ⟨⟨⟩, t7, -, h⟩ := bind_some_inv h
  simp only [StateT.run_pure] at h
  obtain ⟨rfl, rfl⟩ := h
  exact bv_lens h6

/-! ### One block and one side -/

theorem take_succ_of {α : Type} {xs : List α} {j : Nat} {a : α} (h : xs[j]? = some a) :
    xs.take (j + 1) = xs.take j ++ [a] := by
  rw [List.take_add_one, h]; rfl

/-- **`blocksTo` after one more block.** -/
theorem blocksTo_succ {l : Model.LayoutRust} {pt : List E} {k : Nat} {sw : List E} {sb : E} {S : SideVals}
    {bl : List BusBlock} {f : List (List Form)} {j : Nat} {b : BusBlock} (hb : bl[j]? = some b)
    (hj : j < S.tsel.length) :
    blocksTo l pt k sw sb S bl f (j + 1) =
      Model.sideStepRust l.tables pt k sw sb (blocksTo l pt k sw sb S bl f j) (S.tsel.getD j 0, b) := by
  have hz : (S.tsel.zip bl)[j]? = some (S.tsel.getD j 0, b) := by
    rw [List.getElem?_zip_eq_some]
    exact ⟨by rw [List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj], hb⟩
  unfold blocksTo
  rw [take_succ_of hz, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **`capsTo` after one more block.** -/
theorem capsTo_succ {l : Model.LayoutRust} {k j : Nat} {b : BusBlock} (hb : (sideBlocks l k)[j]? = some b) :
    ((sideBlocks l k).take (j + 1)).foldl (blockStep k) (fcAt l k) =
      blockStep k (((sideBlocks l k).take j).foldl (blockStep k) (fcAt l k)) b := by
  rw [take_succ_of hb, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **`fcAt` after one more side.** -/
theorem fcAt_succ (l : Model.LayoutRust) (k : Nat) :
    fcAt l (k + 1) = (sideBlocks l k).foldl (blockStep k) (fcAt l k) := by
  unfold fcAt
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- **The capacities after all of side `k`'s blocks are the next side's.** -/
theorem capsTo_all (l : Model.LayoutRust) (k : Nat) : capsTo l k (sideBlocks l k).length = (fcAt l (k + 1)).2 := by
  rw [capsTo, List.take_length, fcAt_succ]

/-- **`sidesTo` after one more side**: the side's selectors `S`, its blocks done (`n = |tables| = |blocks|`). -/
theorem sidesTo_succ {l : Model.LayoutRust} {pt tv w : List E} {b : E} {fp0 fp1 : List E} {k : Nat}
    {fs : List (List Form)} {ts : List E} {S : SideVals} {fn : List (List Form)} {pr : E}
    (hs : sidesTo l pt tv w b fp0 fp1 k = some (fs, ts))
    (hv : sideVals pt (sideArgs l w b fp0 fp1 k).2.1 (sideArgs l w b fp0 fp1 k).2.2.1
      (sideArgs l w b fp0 fp1 k).2.2.2.2 = some S)
    (hb : blocksTo l pt k (sideArgs l w b fp0 fp1 k).2.2.2.1 (sideArgs l w b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs
      (min S.tsel.length (sideBlocks l k).length) = (fn, pr)) :
    sidesTo l pt tv w b fp0 fp1 (k + 1) =
      some (fn, ts ++ [tv.getD k 0 + S.known + ((S.fsel ++ S.tsel).foldl (· + ·) 0 + 1) + pr]) := by
  have hz : ((S.tsel.zip (sideBlocks l k)).take (min S.tsel.length (sideBlocks l k).length)) =
      S.tsel.zip (sideBlocks l k) := by
    rw [List.take_of_length_le (by rw [List.length_zip])]
  unfold blocksTo at hb
  rw [hz] at hb
  unfold sideVals at hv
  obtain ⟨fsel, h1, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨tsel, h2, hv⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨known, h3, hv⟩ := Option.bind_eq_some_iff.1 hv
  simp only [Option.pure_def, Option.some.injEq] at hv
  subst hv
  simp only [sidesTo, hs, Option.bind_eq_bind, Option.bind_some]
  generalize hA : sideArgs l w b fp0 fp1 k = A at h1 h2 h3 hb
  obtain ⟨bl, L, fp, sw, sb⟩ := A
  have hbl : bl = sideBlocks l k := by rw [← sideArgs_blocks l w b fp0 fp1 k, hA]
  subst hbl
  simp only [Model.sideRust, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, hb]
  rfl

/-- **`spentTo` through side `k`**: side `k`'s `sideP` (three framework blocks on the push and pull sides). -/
theorem spentTo_side (l : Model.LayoutRust) (bc : Model.BytecodeRust) {k : Nat} (hk : k < 3) :
    spentTo l bc (18 + k) = spentTo l bc (17 + k) +
      sideP k (if k < 2 then 3 else 0) (busDepth l) (fcAt l k) (sideBlocks l k) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
    simp only [spentTo, vbbParts, busDepth, List.take, List.sum_cons, List.sum_nil, sideBlocks, Nat.reduceAdd,
      Nat.reduceLT, ↓reduceIte] <;> omega

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.blocksTo_shape' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms blocksTo_shape

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.sidesTo_succ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sidesTo_succ

/--
info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.Blk.spentTo_side' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spentTo_side

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
