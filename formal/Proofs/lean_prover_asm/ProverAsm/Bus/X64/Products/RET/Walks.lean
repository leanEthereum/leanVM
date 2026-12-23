module

public import ProverAsm.Bus.X64.Products.R.Walks
public meta import ProverAsm.Bus.X64.Products.R.Walks

/-!
# `gkr::prove_products_with`: `RET`'s walks and their edges

From `res` the result stored and `drop_glue` of the layers called (back at `RET.dg`), then the
three clones' `free`s (each skipped for a capacity of `0`: `RET.dg → RET.f1 → RET.f2 → RET.f3`),
then the return (`exitOk`: RSP and the callee-saved registers restored, the return address the
entry's, ghost 16).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

namespace RET

@[expose] public section

/-- The ranges `RET`'s leaves write: the local area, its return slot, the result (own region 0). -/
def lims : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8), (own 0, 0, 96)]

end

sym_walk wkRes := run code jumpTargets stops res.i res.S
sym_walk wkDg := run code jumpTargets stops dg.i dg.S
sym_walk wkF1 := run code jumpTargets stops f1.i f1.S
sym_walk wkF2 := run code jumpTargets stops f2.i f2.S
sym_walk wkF3 := run code jumpTargets stops f3.i f3.S

public section

/-- `drop_glue` of the layers, from `res`. -/
theorem callResDg : callOk2 [] [] [] res dg 25 wkRes.S0 lims [] [] = true := by heavy_decide

/-- A clone's `free`, or none for a capacity of `0`. -/
theorem callDgF1 : callOk2 [] [] [] dg f1 25 wkDg.S1 lims [] [] = true := by heavy_decide
theorem okDgF1 : edgeOk2 [] dg f1 25 wkDg.S0 lims = true := by heavy_decide
theorem callF1F2 : callOk2 [] [] [] f1 f2 25 wkF1.S1 lims [] [] = true := by heavy_decide
theorem okF1F2 : edgeOk2 [] f1 f2 25 wkF1.S0 lims = true := by heavy_decide
theorem callF2F3 : callOk2 [] [] [] f2 f3 25 wkF2.S1 lims [] [] = true := by heavy_decide
theorem okF2F3 : edgeOk2 [] f2 f3 25 wkF2.S0 lims = true := by heavy_decide

/-- **The return.** -/
theorem exitF3 : exitOk 48 f3.toCut wkF3.S0 (.var 16) [(8, 0, 3072), (9, 0, 8), (0, 0, 48)] = true := by
  heavy_decide

end

end RET

end ProverAsm.Bus.X64.Products
