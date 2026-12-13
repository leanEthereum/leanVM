/-
  Guest.Count.Fn.verify_bus_gkr

  `verify_bus_gkr`'s words interface at the deployed frame sizes (`vbgWords`), from the words certificates
  (`wSK`) and its radix-four layers' bounds (`gls_totalLeOn`, `glsPB_le_glsB`). Its largest bound is
  `Count/VbgMax`'s.
-/

module

public import Guest.CoreRef
public import Guest.Functions.Gkr.VbgWords
public import Guest.Functions.Gkr.GlsWords
public import Guest.Data.NameStrings
public import Guest.Count.Words
import Guest.Count.Fast
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- The radix-four layers' loops' words per iteration (`gkr_layer__L{p}_L{o}_loop0`). -/
noncomputable def kGl (p o : ℕ) : ℕ :=
  wSK (Functions.Tables.glLoopName p o) - BytecodeLevel.fs (Functions.Tables.glLoopName p o)

theorem gl_loops_totalLeOn : ∀ p < 4, ∀ o < 2,
    TotalLeOn coreProgram BytecodeLevel.fs (Functions.Tables.glLoopName p o) LoopPre
      (fun a => logG (a.getD 1 0) * kGl p o + BytecodeLevel.fs (Functions.Tables.glLoopName p o)) := by
  intro p hp o ho
  simpa only [kGl, wSKt_eq] using wSKt_totalLeOn (j := wIdx (Functions.Tables.glLoopName p o))
    (f := Functions.Tables.glLoopName p o) (by interval_cases p <;> interval_cases o <;> decide +kernel)

/-- The radix-four layers' loops' frames are within their words per iteration. -/
theorem gl_loops_fit : ∀ p < 4, ∀ o < 2, BytecodeLevel.fs (Functions.Tables.glLoopName p o) ≤ kGl p o := by
  intro p hp o ho
  unfold kGl
  rw [← fsFast_eq, ← wSKFast_eq]
  interval_cases p <;> interval_cases o <;> decide +kernel

/-- **`verify_bus_gkr`'s words facts at `BytecodeLevel.fs`.** -/
noncomputable def vbgWords : Functions.Tables.VbgWords BytecodeLevel.fs where
  KL := Functions.Tables.glsKL BytecodeLevel.fs kGl
  K8 := wSK (fn_idx% verify_bus_gkr_loop0) - BytecodeLevel.fs (fn_idx% verify_bus_gkr_loop0)
  hL := Functions.Tables.gls_totalLeOn BytecodeLevel.fs_tailKey_le gl_loops_totalLeOn
  h8 := by simpa only [wSKt_eq] using wSKt_totalLeOn (j := idx% verify_bus_gkr_loop0) (by decide +kernel)
  hP o ho n hn r hr := (Functions.Tables.glsPB_le_glsB BytecodeLevel.fs_tailKey_le gl_loops_fit ho hr).trans
    (Functions.Tables.glsB_le_KL _ _ ho hn hr)

end
end LeanVM.Guest.Count
