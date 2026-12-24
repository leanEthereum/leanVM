module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W3
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W3

/-!
# `tables`' phase E: the walks from `eBC` to `eB14`

`memory_cols`' address `prod(fp, o, 0)` built inline: its key's buffer, the key `[min(fp, o), max(fp, o)]` (ghosts 50
and 51, `minV`, `maxV`), its leaf, a record at the frame's 408.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wEBC := run code jt cutsE eBC.i eBC.S

sym_walk wEM13 := run code jt cutsE eM13.i eM13.S

sym_walk wEB13 := run code jt cutsE eB13.i eB13.S

sym_walk wEM14 := run code jt cutsE eM14.i eM14.S

sym_walk wEB14 := run code jt cutsE eB14.i eB14.S

theorem eBC_regs : wEBC.S0.reg .rsp = some (.ptr 0 0) ∧ wEBC.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem eBC_call : callOk2 [] [(.rax, 48)] [] eBC eM13 10 wEBC.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eBC_writes : (recsEL.all fun q => untouched wEBC.S0 0 q.1 q.2) = true := by decide +kernel

theorem eM13_edge : edgeOk2 [] eM13 eB13 10 wEM13.S1 [] = true := by decide +kernel

theorem eM13_within : writesWithin wEM13.S1 [] = true := by decide +kernel

theorem eB13_regs : wEB13.S0.reg .rsp = some (.ptr 0 0) ∧ wEB13.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `eB13` to `eM14`: the key's words the ghosts 50, 51. -/
theorem eB13_call : callOk2 [(50, minV 33 32), (51, maxV 33 32)] [(.rax, 49)] [] eB13 eM14 11 wEB13.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem eB13_writes : (recsEL.all fun q => untouched wEB13.S0 0 q.1 q.2) = true := by decide +kernel

theorem eM14_edge : edgeOk2 [] eM14 eB14 11 wEM14.S1 [] = true := by decide +kernel

theorem eM14_within : writesWithin wEM14.S1 [] = true := by decide +kernel

/-- `prod(fp, o, 0)` at the frame's 408. -/
theorem eB14_edge : edgeOk2 [] eB14 eD5 10 wEB14.S0 limF = true := by decide +kernel

theorem eB14_within : writesWithin wEB14.S0 limF = true := by decide +kernel

theorem eB14_inline :
    (formW 408 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord eB14 wEB14.S0) = true := by
  decide +kernel

theorem eB14_len : wroteLen wEB14.S0 11 = true := by decide +kernel

theorem eB14_writes : (recsEL.all fun q => untouched wEB14.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
