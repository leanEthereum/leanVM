module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W2

/-!
# `tables`' phase F: the walks from `fD1` to `fD2`

`prod(f_pc, v3_0, 0)` built inline: its key's buffer and its leaf from `malloc`, the key sorted by the code's `cmov`s
against the constant column `f_pc` (`5`), the form at the frame's 88.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFD1 := run code jt cutsF fD1.i fD1.S

sym_walk wFM3 := run code jt cutsF fM3.i fM3.S

sym_walk wFB3 := run code jt cutsF fB3.i fB3.S

sym_walk wFM4 := run code jt cutsF fM4.i fM4.S

sym_walk wFB4 := run code jt cutsF fB4.i fB4.S

/-- A two-column key's columns, sorted, of the ghost `x` and the constant column `c`: `min(x, c)` and `max(x, c)`,
as the code's `cmov`s compute them. -/
def minC (x c : Nat) : Sym := .ite (.cmp .ult .W64 (.var x) (.lit c)) (.var x) (.lit c)

def maxC (x c : Nat) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (.var x) (.lit c))) (.not (.cmp .eq .W64 (.var x) (.lit c)))) (.var x) (.lit c)

/-- The frame's records at `fD1`: those from `fN` on, `col(v3_0, 0)`. -/
def recsD1 : List (Nat × Nat) := recsFN ++ [(200, 24)]

theorem fD1_regs : wFD1.S0.reg .rsp = some (.ptr 0 0) ∧ wFD1.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `fD1` to `fM3`. -/
theorem fD1_call : callOk2 [] [(.rax, 48)] [] fD1 fM3 10 wFD1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fD1_writes : (recsD1.all fun q => untouched wFD1.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM3` to `fB3`: region 10. -/
theorem fM3_edge : edgeOk2 [] fM3 fB3 10 wFM3.S1 [] = true := by decide +kernel

theorem fM3_within : writesWithin wFM3.S1 [] = true := by decide +kernel

theorem fB3_regs : wFB3.S0.reg .rsp = some (.ptr 0 0) ∧ wFB3.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `fB3` to `fM4`: the key's words the ghosts 50, 51. -/
theorem fB3_call : callOk2 [(50, minC 35 5), (51, maxC 35 5)] [(.rax, 49)] [] fB3 fM4 11 wFB3.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem fB3_writes : (recsD1.all fun q => untouched wFB3.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM4` to `fB4`: region 11. -/
theorem fM4_edge : edgeOk2 [] fM4 fB4 11 wFM4.S1 [] = true := by decide +kernel

theorem fM4_within : writesWithin wFM4.S1 [] = true := by decide +kernel

/-- **The form at the frame's 88**, from `fB4` to `fD2`, which drops regions 10 and 11. -/
theorem fB4_edge : edgeOk2 [] fB4 fD2 10 wFB4.S0 limF = true := by decide +kernel

theorem fB4_within : writesWithin wFB4.S0 limF = true := by decide +kernel

theorem fB4_cov : (fB4.dirty ++ limF).all (coveredP [] [] fB4 fD2 10) = true := by decide +kernel

theorem fB4_inline :
    (formW 88 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord fB4 wFB4.S0) = true := by
  decide +kernel

theorem fB4_len : wroteLen wFB4.S0 11 = true := by decide +kernel

theorem fB4_writes : (recsD1.all fun q => untouched wFB4.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
