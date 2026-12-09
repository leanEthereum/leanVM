/-
  LeanVM.Guest.B1.Tables.Vt.AsmForms

  The tables' evaluations as the specification's table loop reads them, and every table's three
  bus forms evaluated at its evaluations: the guest's form values.
-/

module

import LeanVM.Guest.B1.Tables.Vt.FormsT0
import LeanVM.Guest.B1.Tables.Vt.FormsT1
import LeanVM.Guest.B1.Tables.Vt.FormsT2
import LeanVM.Guest.B1.Tables.Vt.FormsT3
import LeanVM.Guest.B1.Tables.Vt.FormsT4
import LeanVM.Guest.B1.Tables.Vt.FormsT5
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.B1.Tables.Vt.SpecTotals
public import LeanVM.Guest.B1.Tables.Vt.Pi
public import LeanVM.Guest.B1.Tables.Vt.SpecLayout
public import LeanVM.Guest.B1.Tables.Vt.SpecBus
public import LeanVM.Guest.B1.Tables.Vt.PullSels

/-!
# The evaluations and the forms' values

`vtEvT σ t`: table `t`'s `width_t` evaluations, the guest's values at `vtEvB (base_t + c)`, and
for `KECCAK` the row index's value the guest computes; `vtEvsT σ`: the six lists, whose
evaluations read (`sentOf`) are the `N_COL_EVALS` words (`vt_evsT_sent`).
`vt_forms_val`: table `t`'s three bus forms, evaluated at its evaluations, are the guest's form
values `vtFV[t]` (push, pull, count), on the window `VtF`, given the blocks' selectors and the pull
blocks' copies of the push ones (`VtPullSelsH`, generated in `PullSels`), which are read outside it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (accFold_spec accumulateSide_fst blockSel sentVals sentOf)

@[expose] public section

/-- The `KECCAK` table's index among the tables. -/
abbrev vtKT : ℕ := 5

/-- The `KECCAK` table's row index column, which the verifier computes rather than reads. -/
abbrev vtKIdx : ℕ := 105

/-- The two are the guest's `TABLE_KECCAK` and `KECCAK_IDX_COL`, and the specification's. -/
theorem vtKT_eq : vtKT = guest_const% TABLE_KECCAK ∧ vtKT = opKeccak := ⟨rfl, rfl⟩

theorem vtKIdx_eq : vtKIdx = guest_const% KECCAK_IDX_COL ∧ vtKIdx = keccakIdx :=
  ⟨rfl, by decide +kernel⟩

/-- The tables' widths. -/
def vtWd : List ℕ := [13, 13, 7, 14, 14, 159]

theorem vtWd_eq : ∀ t < 6, (tables.getD t default).width = vtWd.getD t 0 := by decide +kernel

/-- The number of evaluations each table's loop reads (the guest's `N_TABLE_EVALS`). -/
def vtNE : List ℕ := [13, 13, 7, 14, 14, 158]

/-- Each table's first evaluation read (the guest's `TABLE_COL_BASE`). -/
def vtB7 : List ℕ := [0, 13, 26, 33, 47, 61]

/-- Table `t`'s column `c`: the evaluation read for it, or for `KECCAK`'s row index the value the
guest computes. -/
def vtEvAt (σ : Val) (t c : ℕ) : E :=
  if t = vtKT ∧ c = vtKIdx then σ (.n (val% «verify_tables» "col_evals[105]"))
  else σ (.n (vtEvB (vtB7.getD t 0 + if t = vtKT ∧ vtKIdx < c then c - 1 else c)))

/-- Table `t`'s evaluations. -/
def vtEvT (σ : Val) (t : ℕ) : List E := (List.range (vtWd.getD t 0)).map (vtEvAt σ t)

/-- The six tables' evaluations. -/
def vtEvsT (σ : Val) : List (List E) := (List.range 6).map (vtEvT σ)

theorem vt_evT_getD (σ : Val) (t c : ℕ) (hc : c < vtWd.getD t 0) :
    (vtEvT σ t).getD c 0 = vtEvAt σ t c := by
  rw [vtEvT, List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

theorem vt_range_add_map (f : ℕ → E) (a b : ℕ) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map fun c ↦ f (a + c) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

theorem vtEvsT_length (σ : Val) : (vtEvsT σ).length = 6 := by simp [vtEvsT]

/-- The evaluations fit the tables' widths. -/
theorem vt_evsT_widths (σ : Val) {α : Type} (X : List α) :
    ∀ p ∈ List.zip (List.zip tables X) (vtEvsT σ), p.2.length = p.1.1.width := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi7 : i < 6 := by simp only [List.length_zip, vtEvsT_length] at hi; omega
  simp only [List.getElem_zip, vtEvsT, List.getElem_map, List.getElem_range, vtEvT,
    List.length_map, List.length_range]
  rw [← List.getD_eq_getElem tables default (by simp [tables]; omega), vtWd_eq i hi7]

/-- `sentVals` of a map of the columns: the sent columns' values. -/
theorem vt_sentVals_map (op : ℕ) (f : ℕ → E) :
    ∀ cols : List ℕ, sentVals op cols (cols.map f) = (cols.filter (sent op ·)).map f
  | [] => rfl
  | c :: cols => by
    simp only [List.map_cons, sentVals, List.filter_cons, vt_sentVals_map op f cols]
    split_ifs <;> rfl

/-- The `KECCAK` table's columns read: all but the row index. -/
theorem vt_keccak_sent : (List.range 159).filter (sent opKeccak ·) =
    (List.range 158).map fun c ↦ if c < vtKIdx then c else c + 1 := by
  unfold sent
  rw [← vtKIdx_eq.2]
  decide +kernel

/-- Table `t`'s evaluations read, as `sentOf` reads them. -/
theorem vt_sentVals_evT (σ : Val) (t : ℕ) (ht : t < 6) :
    sentVals (tables.getD t default).opcode (List.range (tables.getD t default).width)
      (vtEvT σ t) = (List.range (vtNE.getD t 0)).map fun c ↦ σ (.n (vtEvB (vtB7.getD t 0 + c))) := by
  rw [vtWd_eq t ht, vtEvT, vt_sentVals_map]
  by_cases hk : t = 5
  · subst hk
    simp only [show (tables.getD 5 default).opcode = opKeccak from rfl, vtWd, vtNE,
      List.getD_cons_succ, List.getD_cons_zero, vt_keccak_sent, List.map_map]
    refine List.map_congr_left fun c hc ↦ ?_
    have hc' := List.mem_range.mp hc
    simp only [Function.comp_apply, vtEvAt, vtKT, vtKIdx, true_and]
    split_ifs <;> first | omega | congr 3
  · have hop : (tables.getD t default).opcode ≠ opKeccak := by
      interval_cases t <;> first | omega | decide
    rw [List.filter_eq_self.2 (fun c _ ↦ by
      simp only [sent, beq_false_of_ne hop, Bool.false_and, Bool.not_false])]
    have hw : vtWd.getD t 0 = vtNE.getD t 0 := by interval_cases t <;> first | omega | rfl
    rw [hw]
    refine List.map_congr_left fun c _ ↦ ?_
    simp [vtEvAt, vtKT, hk]

/-- The evaluations read, table by table, are the `N_COL_EVALS` words. -/
theorem vt_sentT_flatten (σ : Val) : ((List.range 6).map fun t ↦ (List.range (vtNE.getD t 0)).map
    fun c ↦ σ (.n (vtEvB (vtB7.getD t 0 + c)))).flatten = vtEvs σ := by
  rw [show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl, vtEvs,
    show (219 : ℕ) = 13 + 13 + 7 + 14 + 14 + 158 from rfl, vt_range_add_map,
    vt_range_add_map, vt_range_add_map, vt_range_add_map, vt_range_add_map]
  simp only [vtNE, vtB7, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add,
    Nat.reduceAdd]

/-- **The words the table loop reads**: each table's evaluations read, in turn, are the
`N_COL_EVALS` words. -/
theorem vt_evsT_sent (σ : Val) (X : List (Table × ℕ × List Form × E))
    (hX : X.map (·.1) = tables) : (List.zip X (vtEvsT σ)).flatMap sentOf = vtEvs σ := by
  have hXl : X.length = 6 := by simpa [tables] using congrArg List.length hX
  rw [← vt_sentT_flatten, List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp [vtEvsT, hXl]
  · intro i h1 h2
    have hi : i < 6 := by simpa using h2
    have hXi : (X[i]'(by omega)).1 = tables.getD i default := by
      rw [List.getD_eq_getElem _ _ (by simp [tables]; omega)]
      simp only [← hX, List.getElem_map]
    simp only [List.getElem_map, List.getElem_zip, sentOf, vtEvsT, List.getElem_range, hXi]
    exact vt_sentVals_evT σ i hi

theorem vt_hev4 (σ : Val) : ∀ c < 14, σ (.n (vtEvB (47 + c))) = (vtEvT σ 4).getD c 0 :=
  fun c hc ↦ by
    rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
    simp [vtEvAt, vtB7]

/-- The `KECCAK` table's evaluations read: column `c`, skipping the row index. -/
theorem vt_hev5 (σ : Val) : ∀ c < 158, σ (.n (vtEvB (61 + c))) =
    (vtEvT σ 5).getD (if c < 105 then c else c + 1) 0 := fun c hc ↦ by
  rw [vt_evT_getD σ _ _ (by
    simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; split_ifs <;> omega)]
  simp only [vtEvAt, vtKT, vtKIdx, vtB7, true_and, List.getD_cons_succ, List.getD_cons_zero]
  split_ifs <;> first | omega | congr 3

theorem vt_hidx5 (σ : Val) : σ (.n (val% «verify_tables» "col_evals[105]")) = (vtEvT σ 5).getD 105 0 := by
  rw [vt_evT_getD σ _ _ (by simp [vtWd])]; simp [vtEvAt]

/-- A list of length `3`, by its entries. -/
theorem vt_three {α : Type} (l : List α) (h : l.length = 3) (d : α) :
    l = [l.getD 0 d, l.getD 1 d, l.getD 2 d] := by
  match l, h with
  | [a, b, c], _ => rfl

/-- The bus forms' shape: six tables, three sides. -/
theorem vt_forms3_shape (bc : List K) (lm : ℕ) {rows : List ℕ} (hr : rows.length = 6)
    (weights : List E) (β : E) (p memory : List E) (mf bf share tv0 tv1 tv2 : E) :
    (vtAcc2 (layoutOf bc lm rows) weights β p memory mf bf share tv0 tv1 tv2).1.length = 6 ∧
      ∀ t < 6, ((vtAcc2 (layoutOf bc lm rows) weights β p memory mf bf share tv0 tv1 tv2).1.getD t
        []).length = 3 := by
  obtain ⟨hpush, hpull, hcount⟩ := vt_layout_blocks bc lm hr
  have own := vt_blocks_owner_lt rows
  obtain ⟨h6, h3⟩ := vt_forms0_shape
  simp only [vtAcc2, vtAcc1, vtAcc0, hpush, hpull, hcount, accumulateSide_fst]
  obtain ⟨l1, r1, -, -⟩ := accFold_spec 0 (by norm_num) weights β _ _ h6 h3
    (fun x hx ↦ own.1 _ (List.of_mem_zip hx).2)
  obtain ⟨l2, r2, -, -⟩ := accFold_spec 1 (by norm_num) weights β _ _ l1 r1
    (fun x hx ↦ own.2.1 _ (List.of_mem_zip hx).2)
  obtain ⟨l3, r3, -, -⟩ := accFold_spec 2 (by norm_num) [1] 0 _ _ l2 r2
    (fun x hx ↦ own.2.2 _ (List.of_mem_zip hx).2)
  exact ⟨l3, r3⟩

/-- The guest's form values: table `t`'s push, pull and count forms. -/
def vtFV : List (List ℕ) :=
  [[2166, 2187, 2196], [2425, 2446, 2455], [2590, 2603, 2608], [2846, 2867, 2876],
    [3131, 3156, 3165], [4951, 5013, 5042]]

/-- **The forms' values.** -/
theorem vt_forms_val {rd : Reader} {σ : Val} (hF : VtF rd σ) (bc : List K)
    (hbc : bc.length = 2 ^ 23) {point : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    (hP : ∀ i < 38, σ (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (3 + i) point)
    (hC : ∀ i < 32, σ (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hpull : VtPullSelsH σ) {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights) {t : ℕ} (ht : t < 6) :
    ((vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point
        [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4")))
        (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0")))
        (σ (.n (val% «verify_tables» "s47.u2.s5#0")))).1.getD t []).map
        (·.evaluate ((vtEvT σ t).getD · 0)) =
      (vtFV.getD t []).map fun v ↦ σ (.n v) := by
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hpull
  have hw : ∀ i < 16, LoadHolds rd (σ (.n (val% «verify_tables» "fp_w"))) i (weights.getD i 0) :=
    fun i hi ↦ by
      have := hW i (by omega)
      rwa [← List.getD_eq_getElem _ 0] at this
  obtain ⟨e0, e1, e2⟩ := vt_forms hbc weights (σ (.n (val% «verify_tables» "beta"))) point
    [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4")))
        (σ (.n (val% «verify_tables» "x@5"))) (σ (.n (val% «verify_tables» "s47.u0.s5#0"))) (σ (.n (val% «verify_tables» "s47.u1.s5#0")))
        (σ (.n (val% «verify_tables» "s47.u2.s5#0"))) (fun c ↦ σ (.n c)) hP hC hr ⟨t, ht⟩ ((vtEvT σ t).getD · 0)
  simp only at e0 e1 e2
  rw [vt_three _ ((vt_forms3_shape bc lm hr _ _ _ _ _ _ _ _ _ _).2 t ht) {}]
  simp only [List.map_cons, List.map_nil, e0, e1, e2]
  interval_cases t
  · have hev : ∀ c < 13, σ (.n (vtEvB (0 + c))) = (vtEvT σ 0).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.map_cons, List.map_nil]
    rw [vtSide00 hF hw hev, vtSide10 hF q0 hw hev, q0, vtSide20 hF hev]
    rfl
  · have hev : ∀ c < 13, σ (.n (vtEvB (13 + c))) = (vtEvT σ 1).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide01 hF hw hev, vtSide11 hF q1 hw hev, q1, vtSide21 hF hev]
    rfl
  · have hev : ∀ c < 7, σ (.n (vtEvB (26 + c))) = (vtEvT σ 2).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide02 hF hw hev, vtSide12 hF q2 hw hev, q2, vtSide22 hF hev]
    rfl
  · have hev : ∀ c < 14, σ (.n (vtEvB (33 + c))) = (vtEvT σ 3).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide03 hF hw hev, vtSide13 hF q3 hw hev, q3, vtSide23 hF hev]
    rfl
  · have hev : ∀ c < 14, σ (.n (vtEvB (47 + c))) = (vtEvT σ 4).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide04 hF hw hev, vtSide14 hF q4 hw hev, q4, vtSide24 hF hev]
    rfl
  · have hev : ∀ c < 158, σ (.n (vtEvB (61 + c))) =
        (vtEvT σ 5).getD (if c < 105 then c else c + 1) 0 := fun c hc ↦ by
      rw [vt_evT_getD σ _ _ (by
        simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; split_ifs <;> omega)]
      simp only [vtEvAt, vtKT, vtKIdx, vtB7, true_and, List.getD_cons_succ, List.getD_cons_zero]
      split_ifs <;> first | omega | congr 3
    have hidx : σ (.n (val% «verify_tables» "col_evals[105]")) = (vtEvT σ 5).getD 105 0 := by
      rw [vt_evT_getD σ _ _ (by simp [vtWd])]; simp [vtEvAt]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide05 (ev := ((vtEvT σ 5).getD · 0)) hF hw hev hidx,
      vtSide15 (ev := ((vtEvT σ 5).getD · 0)) hF q5 hw hev hidx, q5,
      vtSide25 (ev := ((vtEvT σ 5).getD · 0)) hF hev hidx]
    rfl

end
end LeanVM.Guest.B1.Tables
