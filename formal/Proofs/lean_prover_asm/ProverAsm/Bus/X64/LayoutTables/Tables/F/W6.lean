module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W5

/-!
# `tables`' phase F: the walks from `fP` to `fM8`

`prod(f_fp, fp, 0)` built inline: its key's buffer and its leaf from `malloc`, the key `[fp, f_fp]` (`[1, 6]`), both
constant columns.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFP := run code jt cutsF fP.i fP.S

sym_walk wFM7 := run code jt cutsF fM7.i fM7.S

sym_walk wFB7 := run code jt cutsF fB7.i fB7.S

sym_walk wFM8 := run code jt cutsF fM8.i fM8.S

/-- The frame's records at `fP`: those from `fN` on, the array's three forms, `prod(f_pc, pc, 2)`. -/
def recsP : List (Nat × Nat) := recsFN ++ [(104, 24), (128, 24), (152, 24), (200, 24)]

theorem fP_regs : wFP.S0.reg .rsp = some (.ptr 0 0) ∧ wFP.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `fP` to `fM7`. -/
theorem fP_call : callOk2 [] [(.rax, 48)] [] fP fM7 10 wFP.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fP_writes : (recsP.all fun q => untouched wFP.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM7` to `fB7`: region 10. -/
theorem fM7_edge : edgeOk2 [] fM7 fB7 10 wFM7.S1 [] = true := by decide +kernel

theorem fM7_within : writesWithin wFM7.S1 [] = true := by decide +kernel

theorem fB7_regs : wFB7.S0.reg .rsp = some (.ptr 0 0) ∧ wFB7.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `fB7` to `fM8`: the key in region 10. -/
theorem fB7_call : callOk2 [] [(.rax, 49)] [] fB7 fM8 11 wFB7.S0 [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem fB7_writes : (recsP.all fun q => untouched wFB7.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM8` to `fB8`: region 11. -/
theorem fM8_edge : edgeOk2 [] fM8 fB8 11 wFM8.S1 [] = true := by decide +kernel

theorem fM8_within : writesWithin wFM8.S1 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
