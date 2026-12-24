module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W3

/-!
# `tables`' phase F: the walks from `fD2` to `fM6`

`prod(f_fp, v3_0, 0)` built inline: its key's buffer and its leaf from `malloc`, the key sorted against the constant
column `f_fp` (`6`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFD2 := run code jt cutsF fD2.i fD2.S

sym_walk wFM5 := run code jt cutsF fM5.i fM5.S

sym_walk wFB5 := run code jt cutsF fB5.i fB5.S

sym_walk wFM6 := run code jt cutsF fM6.i fM6.S

/-- The frame's records at `fD2`: those at `fD1`, `prod(f_pc, v3_0, 0)`. -/
def recsD2 : List (Nat × Nat) := recsD1 ++ [(88, 24)]

theorem fD2_regs : wFD2.S0.reg .rsp = some (.ptr 0 0) ∧ wFD2.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `fD2` to `fM5`. -/
theorem fD2_call : callOk2 [] [(.rax, 48)] [] fD2 fM5 10 wFD2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fD2_writes : (recsD2.all fun q => untouched wFD2.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM5` to `fB5`: region 10. -/
theorem fM5_edge : edgeOk2 [] fM5 fB5 10 wFM5.S1 [] = true := by decide +kernel

theorem fM5_within : writesWithin wFM5.S1 [] = true := by decide +kernel

theorem fB5_regs : wFB5.S0.reg .rsp = some (.ptr 0 0) ∧ wFB5.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `fB5` to `fM6`: the key's words the ghosts 50, 51. -/
theorem fB5_call : callOk2 [(50, minC 35 6), (51, maxC 35 6)] [(.rax, 49)] [] fB5 fM6 11 wFB5.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem fB5_writes : (recsD2.all fun q => untouched wFB5.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM6` to `fB6`: region 11. -/
theorem fM6_edge : edgeOk2 [] fM6 fB6 11 wFM6.S1 [] = true := by decide +kernel

theorem fM6_within : writesWithin wFM6.S1 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
