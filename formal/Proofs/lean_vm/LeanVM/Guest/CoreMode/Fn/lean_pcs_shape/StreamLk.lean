/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.StreamLk

  The passed stream's families, sound (`EndExec.LkFnOk`): the levels and the final level of a
  leanPCS opening proof, and the levels' loop, which reads nothing through the stream.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Fam
public import LeanVM.Guest.CoreMode.Gen.FnFams
public import LeanVM.Guest.EndExecCoreFn
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorQ
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.ShapeDefs
import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.CursorFam
import LeanVM.Guest.B1.Common.Find

/-!
# The passed stream's families, sound

What `LkFnOk` asks of a function with a passed stream, at an honest instance and a word `M` passed
down to it as its stream (`LkW`): its family's residuals hold at a valuation whose ghost is `M`.

* The levels' and the final level's are the cursor families' (`level1_fam`, `level0_fam`,
  `final_fam`): the record's cursor is `M` moved on to the level (`cursorM_of`).
* The levels' loop reads nothing through the stream: its family accepts no residual.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_shape

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
    LeanVM.Guest.EndExec
open LeanVM.Guest.B1.LeanPcs

public section

/-- The rows family's kind and counts of each level function (`RowData.lean`'s `rows`). -/
theorem rows_levels : rows.lookup fn_idx% «lean_pcs_level__L1_L6» = some (4, levelVals) ∧
    rows.lookup fn_idx% «lean_pcs_level__L0_L5» = some (5, levelVals) ∧
    rows.lookup fn_idx% «lean_pcs_final» = some (3, finalVals) := by
  decide +kernel

/-- **The passed stream's families, sound**: the levels' from their cursor families (`level1_fam`,
`level0_fam`, `final_fam`), then the loop's, which accepts no residual. -/
theorem streamLk_ok (hS : ShapeSound) : ∀ c ∈ lkFams, LkFnOk c := by
  intro c hc
  simp only [lkFams, curFams, curVals, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · intro r hr I hI σ bufs kids ht fn hfn M hM σ' hag v _ hv x hx
    obtain rfl : fn = fn% «lean_pcs_level__L1_L6» := Option.some.inj (hfn.symm.trans (find% «lean_pcs_level__L1_L6»))
    exact level1_fam hS hr hI ht hM σ' v hag hv x (by simpa only [rows_levels.1] using hx)
  · intro r hr I hI σ bufs kids ht fn hfn M hM σ' hag v _ hv x hx
    obtain rfl : fn = fn% «lean_pcs_level__L0_L5» := Option.some.inj (hfn.symm.trans (find% «lean_pcs_level__L0_L5»))
    exact level0_fam hS hr hI ht hM σ' v hag hv x (by simpa only [rows_levels.2.1] using hx)
  · intro r hr I hI σ bufs kids ht fn hfn M hM σ' hag v _ hv x hx
    obtain rfl : fn = fn% «lean_pcs_final» := Option.some.inj (hfn.symm.trans (find% «lean_pcs_final»))
    exact final_fam hS hr hI ht hM σ' v hag hv x (by simpa only [rows_levels.2.2] using hx)
  · intro r hr I hI σ bufs kids ht fn hfn M hM σ' hag v _ hv x hx
    exact (Bool.false_ne_true hx).elim

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_shape
