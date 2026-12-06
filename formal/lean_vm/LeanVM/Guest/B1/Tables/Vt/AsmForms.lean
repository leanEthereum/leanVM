/-
  LeanVM.Guest.B1.Tables.Vt.AsmForms

  The tables' evaluations as the specification's table loop reads them, and every table's three
  bus forms evaluated at its evaluations: the guest's form values.
-/

module

public import LeanVM.Guest.B1.Tables.Vt.AsmRun
public import LeanVM.Guest.B1.Tables.Vt.FormsT0
public import LeanVM.Guest.B1.Tables.Vt.FormsT1
public import LeanVM.Guest.B1.Tables.Vt.FormsT2
public import LeanVM.Guest.B1.Tables.Vt.FormsT3
public import LeanVM.Guest.B1.Tables.Vt.FormsT4
public import LeanVM.Guest.B1.Tables.Vt.FormsT5
public import LeanVM.Guest.B1.Tables.Vt.PullSels
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
public import LeanVM.Guest.B1.Tables.Vt.SelsAll
public import LeanVM.Guest.B1.Tables.Vt.SpecTotals

/-!
# The evaluations and the forms' values

`vtEvT σ t`: table `t`'s `width_t` evaluations, the guest's values at `vtEvB (base_t + c)`;
`vtEvsT σ`: the six lists, whose concatenation is the `153` words read (`vt_evsT_flatten`).
`vt_forms_val`: table `t`'s three bus forms, evaluated at its evaluations, are the guest's form
values `vtFV[t]` (push, pull, count), on the window `VtF`, given the blocks' selectors and the pull
blocks' copies of the push ones (`VtPullSelsH`), which are read outside it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete (accFold_spec accumulateSide_fst blockSel)

@[expose] public section

/-- The tables' widths. -/
def vtW6 : List ℕ := [13, 13, 7, 14, 14, 92]

/-- The tables' first evaluations. -/
def vtB6 : List ℕ := [0, 13, 26, 33, 47, 61]

/-- Table `t`'s evaluations. -/
def vtEvT (σ : Val) (t : ℕ) : List E :=
  (List.range (vtW6.getD t 0)).map fun c ↦ σ (.n (vtEvB (vtB6.getD t 0 + c)))

/-- The six tables' evaluations. -/
def vtEvsT (σ : Val) : List (List E) :=
  [vtEvT σ 0, vtEvT σ 1, vtEvT σ 2, vtEvT σ 3, vtEvT σ 4, vtEvT σ 5]

theorem vt_evT_getD (σ : Val) (t c : ℕ) (hc : c < vtW6.getD t 0) :
    (vtEvT σ t).getD c 0 = σ (.n (vtEvB (vtB6.getD t 0 + c))) := by
  rw [vtEvT, List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

theorem vt_range_add_map (f : ℕ → E) (a b : ℕ) :
    (List.range (a + b)).map f = (List.range a).map f ++ (List.range b).map fun c ↦ f (a + c) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- The six lists are the `153` words. -/
theorem vt_evsT_flatten (σ : Val) : (vtEvsT σ).flatten = vtEvs σ := by
  rw [vtEvs, show (153 : ℕ) = 13 + 13 + 7 + 14 + 14 + 92 from rfl, vt_range_add_map,
    vt_range_add_map, vt_range_add_map, vt_range_add_map, vt_range_add_map]
  simp only [vtEvsT, vtEvT, vtW6, vtB6, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]

theorem vtEvsT_length (σ : Val) : (vtEvsT σ).length = 6 := rfl

theorem vt_tables_six : tables = [tables.getD 0 default, tables.getD 1 default,
    tables.getD 2 default, tables.getD 3 default, tables.getD 4 default, tables.getD 5 default] :=
  rfl

/-- The evaluations fit the tables' widths. -/
theorem vt_evsT_widths (σ : Val) {α : Type} (X : List α) :
    ∀ p ∈ List.zip (List.zip tables X) (vtEvsT σ), p.2.length = p.1.1.width := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have h6 : (vtEvsT σ).length = 6 := rfl
  have hi6 : i < 6 := by simp only [List.length_zip] at hi; omega
  simp only [List.getElem_zip]
  interval_cases i <;> rfl

/-- A list of length `3`, by its entries. -/
theorem vt_three {α : Type} (l : List α) (h : l.length = 3) (d : α) :
    l = [l.getD 0 d, l.getD 1 d, l.getD 2 d] := by
  match l, h with
  | [a, b, c], _ => rfl

/-- The bus forms' shape: six tables, three sides. -/
theorem vt_forms3_shape (bc : List K) (lm : ℕ) {rows : List ℕ} (hr : rows.length = 6)
    (weights : List E) (β : E) (p memory : List E) (mf bf bv tv0 tv1 tv2 : E) :
    (vtAcc2 (layoutOf bc lm rows) weights β p memory mf bf bv tv0 tv1 tv2).1.length = 6 ∧
      ∀ t < 6, ((vtAcc2 (layoutOf bc lm rows) weights β p memory mf bf bv tv0 tv1 tv2).1.getD t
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
  [[2579, 2600, 2609], [2868, 2889, 2898], [3053, 3066, 3071], [3339, 3360, 3369],
    [3664, 3689, 3698], [5454, 5567, 5622]]

/-- The pull blocks' selectors are their push twins' (`vtPullSels0 .. 5`). -/
def VtPullSelsH (σ : Val) : Prop :=
  ([σ (.n (val% «verify_tables» "block_eq_hi[57]")), σ (.n (val% «verify_tables» "block_eq_hi[58]")), σ (.n (val% «verify_tables» "block_eq_hi[59]")), σ (.n (val% «verify_tables» "block_eq_hi[60]")), σ (.n (val% «verify_tables» "block_eq_hi[61]"))] = [σ (.n (val% «verify_tables» "block_eq_hi[3]")), σ (.n (val% «verify_tables» "block_eq_hi[4]")), σ (.n (val% «verify_tables» "block_eq_hi[5]")), σ (.n (val% «verify_tables» "block_eq_hi[6]")), σ (.n (val% «verify_tables» "block_eq_hi[7]"))]) ∧
  ([σ (.n (val% «verify_tables» "block_eq_hi[62]")), σ (.n (val% «verify_tables» "block_eq_hi[63]")), σ (.n (val% «verify_tables» "block_eq_hi[64]")), σ (.n (val% «verify_tables» "block_eq_hi[65]")), σ (.n (val% «verify_tables» "block_eq_hi[66]"))] = [σ (.n (val% «verify_tables» "block_eq_hi[8]")), σ (.n (val% «verify_tables» "block_eq_hi[9]")), σ (.n (val% «verify_tables» "block_eq_hi[10]")), σ (.n (val% «verify_tables» "block_eq_hi[11]")), σ (.n (val% «verify_tables» "block_eq_hi[12]"))]) ∧
  ([σ (.n (val% «verify_tables» "block_eq_hi[67]")), σ (.n (val% «verify_tables» "block_eq_hi[68]")), σ (.n (val% «verify_tables» "block_eq_hi[69]"))] = [σ (.n (val% «verify_tables» "block_eq_hi[13]")), σ (.n (val% «verify_tables» "block_eq_hi[14]")), σ (.n (val% «verify_tables» "block_eq_hi[15]"))]) ∧
  ([σ (.n (val% «verify_tables» "block_eq_hi[70]")), σ (.n (val% «verify_tables» "block_eq_hi[71]")), σ (.n (val% «verify_tables» "block_eq_hi[72]")), σ (.n (val% «verify_tables» "block_eq_hi[73]")), σ (.n (val% «verify_tables» "block_eq_hi[74]"))] = [σ (.n (val% «verify_tables» "block_eq_hi[16]")), σ (.n (val% «verify_tables» "block_eq_hi[17]")), σ (.n (val% «verify_tables» "block_eq_hi[18]")), σ (.n (val% «verify_tables» "block_eq_hi[19]")), σ (.n (val% «verify_tables» "block_eq_hi[20]"))]) ∧
  ([σ (.n (val% «verify_tables» "block_eq_hi[75]")), σ (.n (val% «verify_tables» "block_eq_hi[76]")), σ (.n (val% «verify_tables» "block_eq_hi[77]")), σ (.n (val% «verify_tables» "block_eq_hi[78]")), σ (.n (val% «verify_tables» "block_eq_hi[79]"))] = [σ (.n (val% «verify_tables» "block_eq_hi[21]")), σ (.n (val% «verify_tables» "block_eq_hi[22]")), σ (.n (val% «verify_tables» "block_eq_hi[23]")), σ (.n (val% «verify_tables» "block_eq_hi[24]")), σ (.n (val% «verify_tables» "block_eq_hi[25]"))]) ∧
  ([σ (.n (val% «verify_tables» "block_eq_hi[80]")), σ (.n (val% «verify_tables» "block_eq_hi[81]")), σ (.n (val% «verify_tables» "block_eq_hi[82]")), σ (.n (val% «verify_tables» "block_eq_hi[83]")), σ (.n (val% «verify_tables» "block_eq_hi[84]")), σ (.n (val% «verify_tables» "block_eq_hi[85]")), σ (.n (val% «verify_tables» "block_eq_hi[86]")), σ (.n (val% «verify_tables» "block_eq_hi[87]")), σ (.n (val% «verify_tables» "block_eq_hi[88]")), σ (.n (val% «verify_tables» "block_eq_hi[89]")), σ (.n (val% «verify_tables» "block_eq_hi[90]")), σ (.n (val% «verify_tables» "block_eq_hi[91]")), σ (.n (val% «verify_tables» "block_eq_hi[92]")), σ (.n (val% «verify_tables» "block_eq_hi[93]")), σ (.n (val% «verify_tables» "block_eq_hi[94]")), σ (.n (val% «verify_tables» "block_eq_hi[95]")), σ (.n (val% «verify_tables» "block_eq_hi[96]")), σ (.n (val% «verify_tables» "block_eq_hi[97]")), σ (.n (val% «verify_tables» "block_eq_hi[98]")), σ (.n (val% «verify_tables» "block_eq_hi[99]")), σ (.n (val% «verify_tables» "block_eq_hi[100]")), σ (.n (val% «verify_tables» "block_eq_hi[101]")), σ (.n (val% «verify_tables» "block_eq_hi[102]")), σ (.n (val% «verify_tables» "block_eq_hi[103]")), σ (.n (val% «verify_tables» "block_eq_hi[104]")), σ (.n (val% «verify_tables» "block_eq_hi[105]")), σ (.n (val% «verify_tables» "block_eq_hi[106]")), σ (.n (val% «verify_tables» "block_eq_hi[107]"))] = [σ (.n (val% «verify_tables» "block_eq_hi[26]")), σ (.n (val% «verify_tables» "block_eq_hi[27]")), σ (.n (val% «verify_tables» "block_eq_hi[28]")), σ (.n (val% «verify_tables» "block_eq_hi[29]")), σ (.n (val% «verify_tables» "block_eq_hi[30]")), σ (.n (val% «verify_tables» "block_eq_hi[31]")), σ (.n (val% «verify_tables» "block_eq_hi[32]")), σ (.n (val% «verify_tables» "block_eq_hi[33]")), σ (.n (val% «verify_tables» "block_eq_hi[34]")), σ (.n (val% «verify_tables» "block_eq_hi[35]")), σ (.n (val% «verify_tables» "block_eq_hi[36]")), σ (.n (val% «verify_tables» "block_eq_hi[37]")), σ (.n (val% «verify_tables» "block_eq_hi[38]")), σ (.n (val% «verify_tables» "block_eq_hi[39]")), σ (.n (val% «verify_tables» "block_eq_hi[40]")), σ (.n (val% «verify_tables» "block_eq_hi[41]")), σ (.n (val% «verify_tables» "block_eq_hi[42]")), σ (.n (val% «verify_tables» "block_eq_hi[43]")), σ (.n (val% «verify_tables» "block_eq_hi[44]")), σ (.n (val% «verify_tables» "block_eq_hi[45]")), σ (.n (val% «verify_tables» "block_eq_hi[46]")), σ (.n (val% «verify_tables» "block_eq_hi[47]")), σ (.n (val% «verify_tables» "block_eq_hi[48]")), σ (.n (val% «verify_tables» "block_eq_hi[49]")), σ (.n (val% «verify_tables» "block_eq_hi[50]")), σ (.n (val% «verify_tables» "block_eq_hi[51]")), σ (.n (val% «verify_tables» "block_eq_hi[52]")), σ (.n (val% «verify_tables» "block_eq_hi[53]"))])

/-- **The forms' values.** -/
theorem vt_forms_val {rd : Reader} {σ : Val} (hF : VtF rd σ) (bc : List K)
    (hbc : bc.length = 2 ^ 23) {point : List E} {lm : ℕ} {rows : List ℕ} (hr : rows.length = 6)
    (hP : ∀ i < 51, σ (.n (vtPushPadData.getD i default).2.2.1) =
      blockSel (vtSizesP lm (vtHt rows)) point.length (3 + i) point)
    (hC : ∀ i < 45, σ (.n (vtCountPadData.getD i default).2.2.1) =
      blockSel (vtSizesC (vtHt rows)) point.length i point)
    (hpull : VtPullSelsH σ) {weights : List E} (hwl : weights.length = 16)
    (hW : ReadsAt rd (σ (.n (val% «verify_tables» "fp_w"))) weights) {t : ℕ} (ht : t < 6) :
    ((vtAcc2 (layoutOf bc lm rows) weights (σ (.n (val% «verify_tables» "beta"))) point
        [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5")))
        (σ (.n (val% «verify_tables» "s53.u0.s5#0"))) (σ (.n (val% «verify_tables» "s53.u1.s5#0"))) (σ (.n (val% «verify_tables» "s53.u2.s5#0")))).1.getD t []).map
        (·.evaluate ((vtEvT σ t).getD · 0)) =
      (vtFV.getD t []).map fun v ↦ σ (.n v) := by
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := hpull
  have hw : ∀ i < 16, LoadHolds rd (σ (.n (val% «verify_tables» "fp_w"))) i (weights.getD i 0) :=
    fun i hi ↦ by
      have := hW i (by omega)
      rwa [← List.getD_eq_getElem _ 0] at this
  obtain ⟨e0, e1, e2⟩ := vt_forms hbc weights (σ (.n (val% «verify_tables» "beta"))) point
    [σ (.n (val% «verify_tables» "x@1")), σ (.n (val% «verify_tables» "x@2"))] (σ (.n (val% «verify_tables» "x@3"))) (σ (.n (val% «verify_tables» "x@4"))) (σ (.n (val% «verify_tables» "x@5")))
        (σ (.n (val% «verify_tables» "s53.u0.s5#0"))) (σ (.n (val% «verify_tables» "s53.u1.s5#0"))) (σ (.n (val% «verify_tables» "s53.u2.s5#0"))) (fun c ↦ σ (.n c)) hP hC hr ⟨t, ht⟩ ((vtEvT σ t).getD · 0)
  simp only at e0 e1 e2
  rw [vt_three _ ((vt_forms3_shape bc lm hr _ _ _ _ _ _ _ _ _ _).2 t ht) {}]
  simp only [List.map_cons, List.map_nil, e0, e1, e2]
  have hev : ∀ c < vtW6.getD t 0, σ (.n (vtEvB (vtB6.getD t 0 + c))) = (vtEvT σ t).getD c 0 :=
    fun c hc ↦ (vt_evT_getD σ t c hc).symm
  interval_cases t
  · simp only [vtFV, List.getD_cons_zero, List.map_cons, List.map_nil]
    rw [vtSide00 hF hw hev, vtSide10 hF q0 hw hev, q0, vtSide20 hF hev]
    rfl
  · simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide01 hF hw hev, vtSide11 hF q1 hw hev, q1, vtSide21 hF hev]
    rfl
  · simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide02 hF hw hev, vtSide12 hF q2 hw hev, q2, vtSide22 hF hev]
    rfl
  · simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide03 hF hw hev, vtSide13 hF q3 hw hev, q3, vtSide23 hF hev]
    rfl
  · simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide04 hF hw hev, vtSide14 hF q4 hw hev, q4, vtSide24 hF hev]
    rfl
  · simp only [vtFV, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil]
    rw [vtSide05 hF hw hev, vtSide15 hF q5 hw hev, q5, vtSide25 hF hev]
    rfl

end
end LeanVM.Guest.B1.Tables
