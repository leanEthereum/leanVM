module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W4

/-!
# `tables`' phase F: the walks from `fC3` to `fD1`

`col(v3_0, 0)` built inline: its key's buffer and its leaf from `malloc`, the form at the frame's 200.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wFC3 := run code jt cutsF fC3.i fC3.S

sym_walk wFM1 := run code jt cutsF fM1.i fM1.S

sym_walk wFB1 := run code jt cutsF fB1.i fB1.S

sym_walk wFM2 := run code jt cutsF fM2.i fM2.S

sym_walk wFB2 := run code jt cutsF fB2.i fB2.S

/-- The frame's records from `fN` on: the four `Table`s, DEREF's columns. -/
def recsFN : List (Nat × Nat) := recsF ++ [(848, 24)]

theorem fC3_regs : wFC3.S0.reg .rsp = some (.ptr 0 0) ∧ wFC3.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, from `fC3` to `fM1`. -/
theorem fC3_call : callOk2 [] [(.rax, 48)] [] fC3 fM1 10 wFC3.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fC3_writes : (recsFN.all fun q => untouched wFC3.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM1` to `fB1`: region 10. -/
theorem fM1_edge : edgeOk2 [] fM1 fB1 10 wFM1.S1 [] = true := by decide +kernel

theorem fM1_within : writesWithin wFM1.S1 [] = true := by decide +kernel

theorem fB1_regs : wFB1.S0.reg .rsp = some (.ptr 0 0) ∧ wFB1.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `fB1` to `fM2`: the key `[v3_0]` in region 10. -/
theorem fB1_call : callOk2 [] [(.rax, 49)] [] fB1 fM2 11 wFB1.S0 [(0, 0, 2064), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem fB1_writes : (recsFN.all fun q => untouched wFB1.S0 0 q.1 q.2) = true := by decide +kernel

/-- **A block**, from `fM2` to `fB2`: region 11. -/
theorem fM2_edge : edgeOk2 [] fM2 fB2 11 wFM2.S1 [] = true := by decide +kernel

theorem fM2_within : writesWithin wFM2.S1 [] = true := by decide +kernel

/-- **The form at the frame's 200**, from `fB2` to `fD1`, which drops regions 10 and 11. -/
theorem fB2_edge : edgeOk2 [] fB2 fD1 10 wFB2.S0 limF1 = true := by decide +kernel

theorem fB2_within : writesWithin wFB2.S0 limF1 = true := by decide +kernel

theorem fB2_cov : (fB2.dirty ++ limF1).all (coveredP [] [] fB2 fD1 10) = true := by decide +kernel

theorem fB2_inline :
    (formW 200 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 35]).all (hasWord fB2 wFB2.S0) = true := by
  decide +kernel

theorem fB2_len : wroteLen wFB2.S0 11 = true := by decide +kernel

theorem fB2_writes : (recsFN.all fun q => untouched wFB2.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
