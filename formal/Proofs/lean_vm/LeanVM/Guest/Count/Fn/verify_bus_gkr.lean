/-
  LeanVM.Guest.Count.Fn.verify_bus_gkr

  `verify_bus_gkr`'s words interface at the deployed frame sizes (`vbgWords`), from the words certificates
  (`wSK`) and its radix-four layers' bounds (`gls_totalLeOn`, `glsPB_le_glsB`). Its largest bound is
  `Count/VbgMax`'s.
-/

module

public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.B1.Gkr.VbgWords
public import LeanVM.Guest.B1.Gkr.GlsWords
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Count.Words
import LeanVM.Guest.Count.Fast
import Mathlib.Tactic.IntervalCases

namespace LeanVM.Guest.Count

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest

@[expose] public section

/-- The radix-four layers' loops' words per iteration (`gkr_layer__L{p}_L{o}_loop0`). -/
noncomputable def kGl (p o : ℕ) : ℕ :=
  wSK (B1.Tables.glLoopName p o) - Deployed.fs (B1.Tables.glLoopName p o)

theorem gl_loops_totalLeOn : ∀ p < 4, ∀ o < 2,
    TotalLeOn coreProgram Deployed.fs (B1.Tables.glLoopName p o) LoopPre
      (fun a => logG (a.getD 1 0) * kGl p o + Deployed.fs (B1.Tables.glLoopName p o)) := by
  intro p hp o ho
  simpa only [kGl, wSKt_eq] using wSKt_totalLeOn (j := wIdx (B1.Tables.glLoopName p o))
    (f := B1.Tables.glLoopName p o) (by interval_cases p <;> interval_cases o <;> decide +kernel)

/-- The radix-four layers' loops' frames are within their words per iteration. -/
theorem gl_loops_fit : ∀ p < 4, ∀ o < 2, Deployed.fs (B1.Tables.glLoopName p o) ≤ kGl p o := by
  intro p hp o ho
  unfold kGl
  rw [← fsFast_eq, ← wSKFast_eq]
  interval_cases p <;> interval_cases o <;> decide +kernel

/-- **`verify_bus_gkr`'s words facts at `Deployed.fs`.** -/
noncomputable def vbgWords : B1.Tables.VbgWords Deployed.fs where
  KL := B1.Tables.glsKL Deployed.fs kGl
  K8 := wSK (fn_idx% verify_bus_gkr_loop0) - Deployed.fs (fn_idx% verify_bus_gkr_loop0)
  hL := B1.Tables.gls_totalLeOn Deployed.fs_tailKey_le gl_loops_totalLeOn
  h8 := by simpa only [wSKt_eq] using wSKt_totalLeOn (j := idx% verify_bus_gkr_loop0) (by decide +kernel)
  hP o ho n hn r hr := (B1.Tables.glsPB_le_glsB Deployed.fs_tailKey_le gl_loops_fit ho hr).trans
    (B1.Tables.glsB_le_KL _ _ ho hn hr)

end
end LeanVM.Guest.Count
