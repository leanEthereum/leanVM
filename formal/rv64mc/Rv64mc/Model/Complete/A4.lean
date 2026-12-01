module

public import Rv64mc.Model.Complete.Goals

/-!
# Completeness, step 4: the table phase

* `tablePhaseComp_goal : TablePhaseCompGoal`: `Comp.tableSumcheck` after the grind and `xi`, the
  target's `dot` of three form powers against the bus's three totals.
* `tableReturns_goal : TableReturnsGoal`: from any transcript, the evaluations are `EvalShaped`:
  the sumcheck's point has `max heights` coordinates (`Returns.sumcheck`), each row its table's
  prefix and width.
* `tableClaimsSized_goal : TableClaimsSizedGoal`: a table's column `base + j` has its table's
  height as kappa (`columnKappas` lays the tables' blocks out from `GLOBAL_COLUMN_BASES`).
-/

namespace Rv64mc.Model

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

public section

/-! ## Step 4 is complete -/

/-- **Step 4 is complete** on the bus's result. -/
theorem tablePhaseComp_goal : TablePhaseCompGoal := by
  intro l L hl hlb bus bus' hbus h3 h6 hrow
  have hb := hlb.bounds
  unfold tablePhaseRust LeanVM.Protocol.Verifier.tablePhase
  rw [hl.tables, show (tablesRust.map TableRust.nConstraints).sum = 2 from rfl,
    show (tables.map Table.nConstraints).sum = 2 by
      simp [tables, Table.nConstraints, Table.width, jumpConstraints], show nTrees = 3 from rfl]
  dsimp only
  rw [show BitVec.ofNat 128 (2 + 3) - 1#128 = BitVec.ofNat 128 (2 + 3 - 1) from rfl,
    grindingBitsRust_ofNat (by norm_num)]
  refine Comp.bindEq (Comp.grindCheck _) (Sim.grindCheck _) fun _ ↦
    Comp.bindEq Comp.sample Sim.sample fun xi ↦ ?_
  have hp : (powersM (limbs xi) (2 + 3)).map ofLimbsW = powers xi (2 + 3) := by
    rw [powersM_eq, List.map_map]
    simp [Function.comp_def, ofLimbsW_limbs]
  have hlen : (powers xi (2 + 3)).length = 5 := rfl
  rw [hp]
  refine Comp.ofOption_bind (dotRust_eq (by rw [List.length_drop, hlen, h3])) ?_
  rw [← hbus.totals, ← hbus.point, ← hl.heights]
  have hf : formsDen bus.forms = formsDen bus'.forms := hbus.forms
  exact Comp.tableSumcheck _ hb.heights hf h6 hrow _ _ _ (by rw [List.length_take, hlen]; rfl)
    (by rw [List.length_drop, hlen]) _

/-! ## The evaluations' shape -/

theorem le_foldl_max : ∀ (H : List ℕ) (a : ℕ), a ≤ H.foldl max a ∧ ∀ h ∈ H, h ≤ H.foldl max a
  | [], a => ⟨le_rfl, by simp⟩
  | x :: H, a => by
    have ih := le_foldl_max H (max a x)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans (le_max_left _ _) ih.1, ?_⟩
    rintro h (rfl | hh)
    · exact le_trans (le_max_right _ _) ih.1
    · exact ih.2 h hh

/-- The rows' reads: each its table's width of scalars, at the prefix of the point. -/
theorem Returns.tableRows (point : List E) :
    ∀ ths : List (TableRust × ℕ), (∀ th ∈ ths, th.2 ≤ point.length) →
      Returns (ths.mapM fun (table, height) ↦ do
          let evaluations ← TM.nextScalars table.width
          Pure.pure (point.take height, evaluations))
        fun rows ↦ List.Forall₂ (fun (e : List E × List E) (th : TableRust × ℕ) ↦
          e.1 = point.take th.2 ∧ e.1.length = th.2 ∧ e.2.length = th.1.width) rows ths
  | [], _ => Returns.pure .nil
  | (t, h) :: ths, hle => by
    rw [List.mapM_cons]
    refine Returns.bind (Returns.bind (Returns.nextScalars _) fun ev hev ↦ Returns.pure
      (R := fun e : List E × List E ↦ e.1 = point.take h ∧ e.1.length = h ∧ e.2.length = t.width)
      ⟨rfl, by rw [List.length_take]; have := hle (t, h) (by simp); simp only at this; omega,
        hev⟩) fun e he ↦ ?_
    refine Returns.bind (Returns.tableRows point ths fun th hth ↦ hle th (by simp [hth]))
      fun rows hrows ↦ Returns.pure (.cons he hrows)

/-- **Step 4's result**: the evaluations' shape. -/
theorem tableReturns_goal : TableReturnsGoal := by
  intro l bus hl
  have hb := hl.bounds
  obtain ⟨htab, -, -, -, -⟩ := hl.shape
  unfold tablePhaseRust tableSumcheckRust
  rw [htab]
  refine Returns.bindAll fun _ ↦ Returns.bindAll fun xi ↦ Returns.bindAll fun target ↦ ?_
  refine Returns.bind (Returns.sumcheck _ _ _) fun chc hch ↦ ?_
  obtain ⟨ch, claim⟩ := chc
  simp only [List.length_replicate] at hch
  have hmax := le_foldl_max l.tableLogHeights 0
  refine Returns.bind (Returns.tableRows ch.reverse _ fun th hth ↦ ?_) fun rows hrows ↦
    Returns.bindAll fun _ ↦ Returns.pure ⟨?_, ch.reverse, by rw [List.length_reverse, hch], hrows⟩
  · rw [List.length_reverse, hch]
    exact hmax.2 _ (List.of_mem_zip hth).2
  · rw [hrows.length_eq, List.length_zip, hb.heights]
    rfl

/-! ## The tables' claims are sized -/

private theorem flatMap_replicate_getElem? {α : Type} (w g : α → ℕ) :
    ∀ (L : List α) (i j : ℕ) (_ : i < L.length), j < w L[i] →
      (L.flatMap fun t ↦ List.replicate (w t) (g t))[((L.take i).map w).sum + j]? = some (g L[i])
  | [], _, _, hi, _ => absurd hi (by simp)
  | a :: L, 0, j, _, hj => by
    simp only [List.getElem_cons_zero] at hj
    simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.flatMap_cons,
      List.getElem_cons_zero]
    rw [List.getElem?_append_left (by simpa using hj), List.getElem?_replicate, ite_eq_left hj]
  | a :: L, i + 1, j, hi, hj => by
    simp only [List.getElem_cons_succ] at hj ⊢
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show w a + (List.map w (List.take i L)).sum + j - w a = (List.map w (List.take i L)).sum + j
        by omega]
    exact flatMap_replicate_getElem? w g L i j (by simpa using hi) hj

private theorem tables_opcode : ∀ (i : ℕ) (hi : i < tables.length), tables[i].opcode = i := by
  decide +kernel

private theorem tables_width : ∀ (i : ℕ) (_hi : i < tables.length) (_ : i < tablesRust.length),
    tablesRust[i].width = tables[i].width := by
  decide +kernel

/-- A table's column `base + j` has its table's height as kappa. -/
theorem columnKappas_table (lm lb : ℕ) (H : List ℕ) (i j : ℕ) (hi : i < tables.length)
    (hj : j < tables[i].width) (hb : i < globalColumnBasesRust.length) :
    (columnKappas lm lb H).getD (globalColumnBasesRust[i] + j) 0 = H.getD i 0 := by
  have hbase : globalColumnBasesRust[i] = 5 + ((tables.take i).map Table.width).sum := by
    simp only [globalColumnBasesRust_eq, globalColumnBases, List.getElem_map, List.getElem_range,
      globalColumnCount, tableWidths, List.map_take]
  have h := flatMap_replicate_getElem? Table.width (fun t ↦ H.getD t.opcode 0) tables i j hi hj
  rw [tables_opcode i hi] at h
  unfold columnKappas
  rw [hbase, List.getD_eq_getElem?_getD, show 5 + ((tables.take i).map Table.width).sum + j =
    5 + (((tables.take i).map Table.width).sum + j) by omega,
    List.getElem?_append_right (by simp), List.length_cons, List.length_cons, List.length_cons,
    List.length_cons, List.length_singleton, Nat.add_sub_cancel_left, h]
  rfl

/-- **Step 4's claims are sized.** -/
theorem tableClaimsSized_goal : TableClaimsSizedGoal := by
  intro l hl evs hev c hc p hp
  obtain ⟨htab, -, -, hvc, -⟩ := hl.shape
  obtain ⟨h6, pt, -, hfa⟩ := hev
  unfold tableClaimsRust at hc
  obtain ⟨⟨base, point, values⟩, hz, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨⟨value, column⟩, hvz, rfl⟩ := List.mem_map.mp hc
  obtain ⟨i, hi, hzi⟩ := List.getElem_of_mem hz
  rw [List.getElem_zip] at hzi
  simp only [Prod.mk.injEq] at hzi
  obtain ⟨hbi, hei⟩ := hzi
  have hiz : i < (globalColumnBasesRust.zip evs).length := hi
  rw [List.length_zip] at hiz
  have hib : i < globalColumnBasesRust.length := by omega
  have hie : i < evs.length := by omega
  have hit : i < (tablesRust.zip l.tableLogHeights).length := by rw [← hfa.length_eq]; exact hie
  have hrel := hfa.get hie hit
  simp only [List.get_eq_getElem, List.getElem_zip, hei] at hrel
  obtain ⟨-, hlen, hw⟩ := hrel
  have hcol : column < values.length := by
    have := (List.mem_zipIdx hvz).2.1
    omega
  have hi6 : i < tables.length := by
    rw [List.length_zip] at hit
    have : tablesRust.length = tables.length := rfl
    omega
  have hj : column < tables[i].width := by
    have := tables_width i hi6 (by rw [List.length_zip] at hit; omega)
    omega
  show point.length = p.variableCount
  rw [hvc _ _ hp, ← hbi, columnKappas_table _ _ _ i column hi6 hj hib, hlen,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]

end

/-- info: 'Rv64mc.Model.tablePhaseComp_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tablePhaseComp_goal

/-- info: 'Rv64mc.Model.tableReturns_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tableReturns_goal

/-- info: 'Rv64mc.Model.tableClaimsSized_goal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tableClaimsSized_goal

end Rv64mc.Model
