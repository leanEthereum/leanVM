/-
  Guest.Functions.VerifySub.Honest.Totals

  The push side's and the stack's totals at the tables' heights, and the sizes `verify_tables`
  reads (`vtSizesP`, `vtSizesC`) against them: facts of the layout alone, apart from an honest
  child's segments (`H/Runs`, `H/Vt`).
-/

module

public import Guest.Functions.VerifySub.Sizes
public import Guest.Functions.Placement.Kappas
public import Guest.Functions.Tables.VerifyTables.SpecLayout

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

@[expose] public section

/-- The push side's total of the memory's log `m` and the heights `hs`. -/
def pushTot (m : ℕ) (hs : List ℕ) : ℕ := ((List.range 54).map fun b ↦ 2 ^ pushKappa m hs b).sum

theorem heights_length6 (rowsN : List ℕ) (h : rowsN.length = 6) :
    (Tables.tableHeightsOf rowsN).length = 6 := by
  simp [Tables.tableHeightsOf, h, tableLogFloors]

theorem colKappa_list : (List.range Tables.nCommittedCols).map
    (fun c ↦ (Tables.colKappaSrc c, Tables.colKappaAdj c)) =
    List.replicate 3 (1, 0) ++ [(0, 19), (7, 6)] ++ List.replicate 13 (2, 0) ++
      List.replicate 13 (3, 0) ++ List.replicate 7 (4, 0) ++ List.replicate 14 (5, 0) ++
      List.replicate 14 (6, 0) ++ List.replicate 28 (7, 0) := by decide

/-- **The stack's total**, column by column. -/
theorem stackTotal_eq (lm h0 h1 h2 h3 h4 h5 : ℕ) :
    Tables.stackTotal (columnKappas lm 19 [h0, h1, h2, h3, h4, h5]) =
      3 * 2 ^ lm + 2 ^ 19 + 64 * 2 ^ h5 + 13 * 2 ^ h0 + 13 * 2 ^ h1 + 7 * 2 ^ h2 +
        14 * 2 ^ h3 + 14 * 2 ^ h4 + 28 * 2 ^ h5 := by
  unfold Tables.stackTotal
  rw [Tables.committedKappas_columnKappas lm _ rfl]
  have e : (List.range Tables.nCommittedCols).map (fun c ↦
      ([0, lm, h0, h1, h2, h3, h4, h5].getD (Tables.colKappaSrc c) 0 + Tables.colKappaAdj c)) =
      ((List.range Tables.nCommittedCols).map
        (fun c ↦ (Tables.colKappaSrc c, Tables.colKappaAdj c))).map
        (fun p ↦ [0, lm, h0, h1, h2, h3, h4, h5].getD p.1 0 + p.2) := by
    rw [List.map_map]; rfl
  rw [e, colKappa_list]
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getD_cons_succ,
    List.getD_cons_zero, smul_eq_mul, Nat.add_zero, pow_add]
  ring

/-- The push side's total over its log-sizes, the `19` of the bytecode's block a variable `t`: the
kernel then never meets the numeral `2 ^ 19` in a sum, which it adds in unary. -/
private theorem pushSum_eq (lm t h0 h1 h2 h3 h4 h5 : ℕ) :
    (([0, lm, t] ++ (List.replicate 5 h0 ++ List.replicate 5 h1 ++ List.replicate 3 h2 ++
        List.replicate 5 h3 ++ List.replicate 5 h4 ++ List.replicate 28 h5)).map (2 ^ ·)).sum =
      1 + 2 ^ lm + 2 ^ t + 5 * 2 ^ h0 + 5 * 2 ^ h1 + 3 * 2 ^ h2 + 5 * 2 ^ h3 + 5 * 2 ^ h4 +
        28 * 2 ^ h5 := by
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul]
  ring

/-- **The push side's total**, block by block. -/
theorem pushTot_eq (lm h0 h1 h2 h3 h4 h5 : ℕ) :
    pushTot lm [h0, h1, h2, h3, h4, h5] =
      1 + 2 ^ lm + 2 ^ 19 + 5 * 2 ^ h0 + 5 * 2 ^ h1 + 3 * 2 ^ h2 + 5 * 2 ^ h3 + 5 * 2 ^ h4 +
        28 * 2 ^ h5 := by
  unfold pushTot
  rw [show (List.range 54).map (fun b ↦ 2 ^ pushKappa lm [h0, h1, h2, h3, h4, h5] b) =
    ((List.range 54).map (pushKappa lm [h0, h1, h2, h3, h4, h5])).map (2 ^ ·) from
    (List.map_map ..).symm, pushKappas_eq]
  exact pushSum_eq lm 19 h0 h1 h2 h3 h4 h5

/-- **The push side fits the stack**: its total is at most the stack's plus one. -/
theorem pushTot_le_stack (lm : ℕ) {hs : List ℕ} (hl : hs.length = 6) :
    pushTot lm hs ≤ Tables.stackTotal (columnKappas lm 19 hs) + 1 := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq, stackTotal_eq]
    omega

theorem pushTot_ge (lm : ℕ) {hs : List ℕ} (hl : hs.length = 6) :
    2 ^ lm + 2 ^ 19 + 1 ≤ pushTot lm hs := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq]
    omega

theorem vtPushPad_tabs : Tables.vtPushPadData.map (·.2.1) =
    List.replicate 5 0 ++ List.replicate 5 1 ++ List.replicate 3 2 ++ List.replicate 5 3 ++
      List.replicate 5 4 ++ List.replicate 28 5 := by decide

theorem vtCountPad_tabs : Tables.vtCountPadData.map (·.2.1) =
    List.replicate 4 0 ++ List.replicate 4 1 ++ List.replicate 2 2 ++ List.replicate 4 3 ++
      List.replicate 4 4 ++ List.replicate 27 5 := by decide

/-- The push side's sizes total the push total. -/
theorem vtSizesP_sum (lm : ℕ) (rows : List ℕ) (hr : rows.length = 6) :
    ((Tables.vtSizesP lm (Tables.vtHt rows)).map (2 ^ ·)).sum =
      pushTot lm (Tables.tableHeightsOf rows) := by
  have hsl := heights_length6 rows hr
  have e : Tables.vtSizesP lm (Tables.vtHt rows) = [0, lm, 19] ++
      (Tables.vtPushPadData.map (·.2.1)).map (Tables.vtHt rows) := by
    simp only [Tables.vtSizesP, List.map_map]; rfl
  rw [e, vtPushPad_tabs]
  match hh : Tables.tableHeightsOf rows, hsl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq, ← pushSum_eq]
    simp only [List.map_append, List.map_replicate, Tables.vtHt, hh, List.getD_cons_succ,
      List.getD_cons_zero]

/-- The count side's sizes total at most the push total. -/
theorem vtSizesC_sum (lm : ℕ) (rows : List ℕ) (hr : rows.length = 6) :
    ((Tables.vtSizesC (Tables.vtHt rows)).map (2 ^ ·)).sum ≤
      pushTot lm (Tables.tableHeightsOf rows) := by
  have hsl := heights_length6 rows hr
  have e : Tables.vtSizesC (Tables.vtHt rows) =
      (Tables.vtCountPadData.map (·.2.1)).map (Tables.vtHt rows) := by
    simp only [Tables.vtSizesC, List.map_map]; rfl
  rw [e, vtCountPad_tabs]
  match hh : Tables.tableHeightsOf rows, hsl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    rw [pushTot_eq]
    simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      smul_eq_mul, Tables.vtHt, hh, List.getD_cons_succ, List.getD_cons_zero]
    have := Nat.two_pow_pos lm
    omega

/-- Each height is at most the push side's depth. -/
theorem height_le_depth (lm : ℕ) {hs : List ℕ} (hl : hs.length = 6) {t : ℕ} (ht : t < 6) :
    hs.getD t 0 ≤ log2Ceil (pushTot lm hs) := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ =>
    have hp := pushTot_eq lm h0 h1 h2 h3 h4 h5
    have := Nat.two_pow_pos lm
    refine Tables.tb_le_log2Ceil_of_two_pow_le ?_
    interval_cases t <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> omega

end
end LeanVM.Guest.Functions.VerifySub
