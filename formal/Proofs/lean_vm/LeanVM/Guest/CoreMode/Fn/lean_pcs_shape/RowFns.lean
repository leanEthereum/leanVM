/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowFns

  The rows families hold at the honest instances of their functions (`rowFams_ok`), given
  `lean_pcs_shape`'s meaning.
-/

module

public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowData
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.RowsAt
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Data.Consts
import LeanVM.Core.Value.Bits
import LeanVM.Guest.Program.LeanPcsOpeningProofs

/-!
# The rows families, sound

For each function of `RowData.lean`'s `rows`: at an honest instance its listed values are at a row
of its kind. `ShapeQ` gives the row its parameters are at, and a check of its body, decided by the
kernel, says that each listed value is loaded from the record's cell of its code, or is such a value
times a constant (`loadsB`, `prodsB`); `lean_pcs_tree`'s are its parameters. `own_of_rows` then gives
`EndExec.OwnOk`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.LeanPcs LeanPcs
open LeanVM.Guest.CoreMode.Own.lean_pcs_shape
open LeanVM.Protocol.Verifier (gen)

public section

/-! ## The bodies' checks -/

theorem level1_loads :
    loadsB (Res.topAtoms (fn% «lean_pcs_level__L1_L6»).body) (.n (param% lean_pcs_level "ls"))
    (lsCodes ++ muCodes) levelLoads = true ∧
    prodsB (Res.topAtoms (fn% «lean_pcs_level__L1_L6»).body) 4 levelLoads levelProds = true := by
  decide +kernel

theorem level0_loads :
    loadsB (Res.topAtoms (fn% «lean_pcs_level__L0_L5»).body) (.n (param% lean_pcs_level "ls"))
    (lsCodes ++ muCodes) levelLoads = true ∧
    prodsB (Res.topAtoms (fn% «lean_pcs_level__L0_L5»).body) 5 levelLoads levelProds = true := by
  decide +kernel

theorem final_loads :
    loadsB (Res.topAtoms (fn% «lean_pcs_final»).body) (.n (param% lean_pcs_final "ls")) lsCodes
    finalLoads = true ∧
        prodsB (Res.topAtoms (fn% «lean_pcs_final»).body) 3 finalLoads finalProds = true := by
  decide +kernel

theorem glued_loads : loadsB (Res.topAtoms (fn% «lean_pcs_glued»).body) (.n (param% lean_pcs_glued "ls"))
    (lsCodes ++ muCodes) gluedLoads = true := by
  decide +kernel

theorem open_loads : loadsB openAtoms openShape headCodes openLoads = true ∧
    prodsB openAtoms 0 openLoads openProds = true := by
  decide +kernel

/-! ## The rows at each function's honest instances -/

variable {r : PRef}

/-- The listed values of a level before the final one, at its row. -/
theorem levelVals_at {n l kind : ℕ} {σ : Val}
    (h : (n, l) ∈ rowsOf kind ∧ ∀ vc ∈ levelLoads ++ levelProds.map (fun q ↦ (q.1, q.2.1)),
      σ (.n vc.1) = ofK (addressOfIndex (field n l vc.2))) :
    ∃ p ∈ rowsOf kind, ∀ vc ∈ levelVals, σ (.n vc.1) = ofK (addressOfIndex (field p.1 p.2 vc.2)) :=
  ⟨(n, l), h.1, h.2⟩

/-- **The rows families hold at their functions' honest instances**, given `lean_pcs_shape`'s meaning. -/
theorem rowFams_ok (hS : ShapeSound) : ∀ c ∈ rowFams, OwnOk c := by
  intro c hc
  simp only [rowFams, rows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- level `0`
    refine own_of_rows fun hr I hI σ bufs kids ht ↦ ?_
    obtain ⟨-, -, ql1, -⟩ := shapeQ_all hS hr I hI
    obtain ⟨n, hq⟩ := ql1 σ bufs kids ht
    obtain ⟨h16, h32, -, -⟩ := hq.shape
    have hlv := (levelCount_bounds h16 h32).1
    exact levelVals_at (level_rows hr hI ht (find% «lean_pcs_level__L1_L6») hq
      ((levelsAt_mem h16 h32).2.2.2.1 rfl).2 (Or.inr ⟨rfl, by omega⟩) level1_loads.1 level1_loads.2)
  · -- a level between
    refine own_of_rows fun hr I hI σ bufs kids ht ↦ ?_
    obtain ⟨-, -, -, ql0, -⟩ := shapeQ_all hS hr I hI
    obtain ⟨n, l, h0, hl, hq⟩ := ql0 σ bufs kids ht
    obtain ⟨h16, h32, -, -⟩ := hq.shape
    exact levelVals_at (level_rows hr hI ht (find% «lean_pcs_level__L0_L5») hq
      ((levelsAt_mem h16 h32).2.2.2.2.1 h0 hl) (Or.inr ⟨rfl, hl⟩) level0_loads.1 level0_loads.2)
  · -- the final level
    refine own_of_rows fun hr I hI σ bufs kids ht ↦ ?_
    obtain ⟨-, -, -, -, -, qf, -⟩ := shapeQ_all hS hr I hI
    obtain ⟨n, hq, hyr⟩ := qf σ bufs kids ht
    obtain ⟨h16, h32, -, -⟩ := hq.shape
    have hlv := (levelCount_bounds h16 h32).1
    obtain ⟨hrow, hv⟩ := level_rows hr hI ht (find% «lean_pcs_final») hq
      ((levelsAt_mem h16 h32).2.2.1 (by omega)) (Or.inl rfl) final_loads.1 final_loads.2
    refine ⟨(n, levelCount n - 1), hrow, fun vc hvc ↦ ?_⟩
    rcases List.mem_append.mp hvc with h | h
    · exact hv vc (List.mem_append_left _ h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact hv _ (List.mem_append_right _ List.mem_cons_self)
      · rw [← Value.gen_pow_eq_ofK, (field_size h16 h32 (levelCount n - 1)).2.2.1]
        exact hyr
  · -- the glued weights
    refine own_of_rows fun hr I hI σ bufs kids ht ↦ ?_
    obtain ⟨-, -, -, -, qg, -⟩ := shapeQ_all hS hr I hI
    obtain ⟨n, l, hl, hq⟩ := qg σ bufs kids ht
    obtain ⟨h16, h32, -, -⟩ := hq.shape
    obtain ⟨hrow, hv⟩ := level_rows hr hI ht (find% «lean_pcs_glued») (prods := []) hq
      ((levelsAt_mem h16 h32).2.1 hl) (Or.inr ⟨rfl, hl⟩) glued_loads rfl
    exact ⟨(n, l), hrow, fun vc hvc ↦ hv vc (List.mem_append_left _ hvc)⟩
  · -- `lean_pcs_open`
    refine own_of_rows fun hr I hI σ bufs kids ht ↦ ?_
    obtain ⟨n, hsz, hnsel⟩ := open_size hS hr hI ht
    have hsz' := hsz
    obtain ⟨h16, h32, -⟩ := hsz'
    have hat := inst_atoms hr hI ht (find% «lean_pcs_open»)
    have hrow := mem_rowsOf h16 h32 ((levelsAt_mem (l := 0) h16 h32).2.2.2.1 rfl).1
    have e1 := loads_env hat (head_cells hsz 0) open_loads.1
    have e2 := prods_env hat hrow e1 open_loads.2
    refine ⟨(n, 0), hrow, fun vc hvc ↦ ?_⟩
    rw [← Value.gen_pow_eq_ofK]
    rcases List.mem_append.mp hvc with h | h
    · exact e1 vc h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact e2 _ List.mem_cons_self
      · rw [(field_size h16 h32 0).2.2.2.2.1]
        exact hnsel
  · -- level `0`'s tree
    refine own_of_rows fun hr I hI σ bufs kids ht ↦ ?_
    obtain ⟨-, -, -, -, -, -, qt1, -⟩ := shapeQ_all hS hr I hI
    obtain ⟨n, h16, h32, hl, hn, hc, hw⟩ := qt1 σ bufs kids ht
    obtain ⟨f0, -, -, -, -, -, -, f7, -, -, -, f11, -⟩ := field_level h16 h32 hl
    refine ⟨(n, 0), mem_rowsOf h16 h32 ((levelsAt_mem h16 h32).2.2.2.1 rfl).2, fun vc hvc ↦ ?_⟩
    rw [← Value.gen_pow_eq_ofK]
    simp only [treeVals, List.mem_cons, List.not_mem_nil, or_false] at hvc
    rcases hvc with rfl | rfl | rfl
    · rw [f0]; exact hn
    · rw [f11]; exact hc
    · rw [f7]; exact hw
  · -- a later level's tree
    refine own_of_rows fun hr I hI σ bufs kids ht ↦ ?_
    obtain ⟨-, -, -, -, -, -, -, qt0⟩ := shapeQ_all hS hr I hI
    obtain ⟨n, l, h0, h16, h32, hl, hn, hc, hw⟩ := qt0 σ bufs kids ht
    obtain ⟨f0, -, -, -, -, -, -, f7, -, -, -, f11, -⟩ := field_level h16 h32 hl
    refine ⟨(n, l), mem_rowsOf h16 h32 ((levelsAt_mem h16 h32).2.2.2.2.2 h0 hl), fun vc hvc ↦ ?_⟩
    rw [← Value.gen_pow_eq_ofK]
    simp only [treeVals, List.mem_cons, List.not_mem_nil, or_false] at hvc
    rcases hvc with rfl | rfl | rfl
    · rw [f0]; exact hn
    · rw [f11]; exact hc
    · rw [f7]; exact hw

end

end LeanVM.Guest.EndExec
