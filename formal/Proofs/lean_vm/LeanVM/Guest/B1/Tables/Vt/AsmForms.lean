/-
  LeanVM.Guest.B1.Tables.Vt.AsmForms

  The tables' evaluations as the specification's table loop reads them, and every table's three
  bus forms evaluated at its evaluations: the guest's form values.
-/

module

import LeanVM.Guest.LitRef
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

`vtEvT σ t`: table `t`'s `width_t` evaluations, the guest's values at `vtEvB (base_t + c)`;
`vtEvsT σ`: the six lists, which together are the `N_COL_EVALS` words (`vt_evsT_read`).
`vt_forms_val`: table `t`'s three bus forms, evaluated at its evaluations, are the guest's form
values `vtFV[t]` (push, pull, count), on the window `VtF`, given the blocks' selectors and the pull
blocks' copies of the push ones (`VtPullSelsH`, generated in `PullSels`), which are read outside it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (accFold_spec accumulateSide_fst blockSel)

@[expose] public section

/-- The `KECCAK` table's width: the evaluations but the five other tables'. -/
abbrev vtKeccakWidth : ℕ := vtNEv - 65

/-- The tables' widths, the number of evaluations each table's loop reads (the guest's
`TABLE_WIDTHS`). -/
def vtWd : List ℕ := [15, 15, 8, 13, 14, lit% vtKeccakWidth]

theorem vtWd_eq : ∀ t < 6, (tables.getD t default).width = vtWd.getD t 0 := by decide +kernel

/-- Each table's first evaluation read (the guest's `TABLE_COL_BASE`). -/
def vtB7 : List ℕ := [0, 15, 30, 38, 51, 65]

/-- Table `t`'s column `c`: the evaluation read for it. -/
def vtEvAt (σ : Val) (t c : ℕ) : E := σ (.n (vtEvB (vtB7.getD t 0 + c)))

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

/-- The evaluations, table by table, are the `N_COL_EVALS` words. -/
theorem vt_evsT_flatten (σ : Val) : (vtEvsT σ).flatten = vtEvs σ := by
  have e : ∀ t, vtEvAt σ t = fun c ↦ σ (.n (vtEvB (vtB7.getD t 0 + c))) := fun _ ↦ rfl
  rw [vtEvsT, show List.range 6 = [0, 1, 2, 3, 4, 5] from rfl, vtEvs,
    show vtNEv = 15 + 15 + 8 + 13 + 14 + lit% vtKeccakWidth from rfl, vt_range_add_map,
    vt_range_add_map, vt_range_add_map, vt_range_add_map, vt_range_add_map]
  simp only [vtEvT, e, vtWd, vtB7, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc, List.getD_cons_zero,
    List.getD_cons_succ, Nat.zero_add, Nat.reduceAdd]

/-- **The words the table loop reads**: each table's evaluations, in turn, are the
`N_COL_EVALS` words. -/
theorem vt_evsT_read (σ : Val) (X : List (Table × ℕ × List Form × E))
    (hX : X.map (·.1) = tables) : (List.zip X (vtEvsT σ)).flatMap (·.2) = vtEvs σ := by
  have hXl : X.length = 6 := by simpa [tables] using congrArg List.length hX
  rw [← vt_evsT_flatten, List.flatMap_def]
  congr 1
  exact List.map_snd_zip (by simp [vtEvsT, hXl])

/-- A list of length `3`, by its entries. -/
theorem vt_three {α : Type} (l : List α) (h : l.length = 3) (d : α) :
    l = [l.getD 0 d, l.getD 1 d, l.getD 2 d] := by
  match l, h with
  | [a, b, c], _ => rfl

/-- The bus forms' shape: six tables, three sides. -/
theorem vt_forms3_shape (bc : List K) (lm : ℕ) {rows : List ℕ} (hr : rows.length = 6)
    (weights : List E) (β : E) (p input memory : List E) (mf bf share tv0 tv1 tv2 : E) :
    (vtAcc2 (layoutOf bc lm rows) weights β p input memory mf bf share tv0 tv1 tv2).1.length = 6 ∧
      ∀ t < 6, ((vtAcc2 (layoutOf bc lm rows) weights β p input memory mf bf share tv0 tv1 tv2).1.getD t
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
  [[(val% «verify_tables» "form@5"), (val% «verify_tables» "form@11"), (val% «verify_tables» "form@15")],
    [(val% «verify_tables» "form@20"), (val% «verify_tables» "form@26"), (val% «verify_tables» "form@30")],
    [(val% «verify_tables» "form@33"), (val% «verify_tables» "form@37"), (val% «verify_tables» "form@39")],
    [(val% «verify_tables» "form@44"), (val% «verify_tables» "form@50"), (val% «verify_tables» "form@54")],
    [(val% «verify_tables» "form@60"), (val% «verify_tables» "form@67"), (val% «verify_tables» "form@71")],
    [(val% «verify_tables» "form@103"), (val% «verify_tables» "form@136"), (val% «verify_tables» "form@167")]]

/-- **The forms' values.** -/
theorem vt_forms_val {rd : Reader} {σ : Val} (hF : VtF rd σ) (bc : List K)
    (hbc : bc.length = 2 ^ 23) {point input : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    (hP : ∀ i < lit% nTableBlocks, σ (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (4 + i) point)
    (hC : ∀ i < lit% nCountBlocks, σ (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hpull : VtPullSelsH σ) {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights) {t : ℕ} (ht : t < 6) :
    ((vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point input
        [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5")))
        (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0")))
        (σ (.n (val% «verify_tables» "s32.u2.s5#0")))).1.getD t []).map
        (·.evaluate ((vtEvT σ t).getD · 0)) =
      (vtFV.getD t []).map fun v ↦ σ (.n v) := by
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hpull
  have hw : ∀ i < 16, LoadHolds rd (σ (.n (val% «verify_tables» "fp_w"))) i (weights.getD i 0) :=
    fun i hi ↦ by
      have := hW i (by omega)
      rwa [← List.getD_eq_getElem _ 0] at this
  obtain ⟨e0, e1, e2⟩ := vt_forms hbc weights (σ (.n (val% «verify_tables» "beta"))) point input
    [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2")), σ (.n (val% «verify_tables» "x@3"))] (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5")))
        (σ (.n (val% «verify_tables» "x@6"))) (σ (.n (val% «verify_tables» "s32.u0.s5#0"))) (σ (.n (val% «verify_tables» "s32.u1.s5#0")))
        (σ (.n (val% «verify_tables» "s32.u2.s5#0"))) (fun c ↦ σ (.n c)) hP hC hr ⟨t, ht⟩ ((vtEvT σ t).getD · 0)
  simp only at e0 e1 e2
  rw [vt_three _ ((vt_forms3_shape bc lm hr _ _ _ _ _ _ _ _ _ _ _).2 t ht) {}]
  simp only [List.map_cons, List.map_nil, e0, e1, e2]
  interval_cases t
  · have hev : ∀ c < 15, σ (.n (vtEvB (0 + c))) = (vtEvT σ 0).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.map_cons, List.map_nil]
    rw [vtSide00 hF hw hev, vtSide10 hF q0 hw hev, q0, vtSide20 hF hev]
    rfl
  · have hev : ∀ c < 15, σ (.n (vtEvB (15 + c))) = (vtEvT σ 1).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide01 hF hw hev, vtSide11 hF q1 hw hev, q1, vtSide21 hF hev]
    rfl
  · have hev : ∀ c < 8, σ (.n (vtEvB (30 + c))) = (vtEvT σ 2).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide02 hF hw hev, vtSide12 hF q2 hw hev, q2, vtSide22 hF hev]
    rfl
  · have hev : ∀ c < 13, σ (.n (vtEvB (38 + c))) = (vtEvT σ 3).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide03 hF hw hev, vtSide13 hF q3 hw hev, q3, vtSide23 hF hev]
    rfl
  · have hev : ∀ c < 14, σ (.n (vtEvB (51 + c))) = (vtEvT σ 4).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide04 hF hw hev, vtSide14 hF q4 hw hev, q4, vtSide24 hF hev]
    rfl
  · have hev : ∀ c < lit% vtKeccakWidth, σ (.n (vtEvB (65 + c))) = (vtEvT σ 5).getD c 0 :=
      fun c hc ↦ by
        rw [vt_evT_getD σ _ _ (by simp only [vtWd, List.getD_cons_zero, List.getD_cons_succ]; omega)]
        simp [vtEvAt, vtB7]
    simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide05 hF hw hev, vtSide15 hF q5 hw hev, q5, vtSide25 hF hev]
    rfl

end
end LeanVM.Guest.B1.Tables
