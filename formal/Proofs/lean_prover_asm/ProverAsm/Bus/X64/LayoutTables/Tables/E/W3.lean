module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W2

/-!
# `tables`' phase E: the walks from `eS` to `eB12`

The operands' buffer (`malloc(120)`), then `col(o, 0)`, `col(k_0, 0)`, `col(k_1, 0)` and `col(k_2, 0)` built inline,
then the constant's leaf (`malloc(544)`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wES := run code jt cutsE eS.i eS.S

sym_walk wEM3 := run code jt cutsE eM3.i eM3.S

sym_walk wEB3 := run code jt cutsE eB3.i eB3.S

sym_walk wEM4 := run code jt cutsE eM4.i eM4.S

sym_walk wEB4 := run code jt cutsE eB4.i eB4.S

sym_walk wEM5 := run code jt cutsE eM5.i eM5.S

sym_walk wEB5 := run code jt cutsE eB5.i eB5.S

sym_walk wED1 := run code jt cutsE eD1.i eD1.S

sym_walk wEM6 := run code jt cutsE eM6.i eM6.S

sym_walk wEB6 := run code jt cutsE eB6.i eB6.S

sym_walk wEM7 := run code jt cutsE eM7.i eM7.S

sym_walk wEB7 := run code jt cutsE eB7.i eB7.S

sym_walk wED2 := run code jt cutsE eD2.i eD2.S

sym_walk wEM8 := run code jt cutsE eM8.i eM8.S

sym_walk wEB8 := run code jt cutsE eB8.i eB8.S

sym_walk wEM9 := run code jt cutsE eM9.i eM9.S

sym_walk wEB9 := run code jt cutsE eB9.i eB9.S

sym_walk wED3 := run code jt cutsE eD3.i eD3.S

sym_walk wEM10 := run code jt cutsE eM10.i eM10.S

sym_walk wEB10 := run code jt cutsE eB10.i eB10.S

sym_walk wEM11 := run code jt cutsE eM11.i eM11.S

sym_walk wEB11 := run code jt cutsE eB11.i eB11.S

sym_walk wED4 := run code jt cutsE eD4.i eD4.S

sym_walk wEM12 := run code jt cutsE eM12.i eM12.S

/-- What an inline form's leaf writes: the frame, the key's buffer (region 11) and the leaf (region 12). -/
def limE1 : List (Nat × Nat × Nat) := [(0, 0, 2064), (11, 0, 8), (12, 0, 544)]

theorem eS_regs : wES.S0.reg .rsp = some (.ptr 0 0) ∧ wES.S0.reg .rdi = some (.lit 120) := by
  decide +kernel

theorem eS_call : callOk2 [] [(.rax, 52)] [] eS eM3 10 wES.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eS_writes : (recsEL.all fun q => untouched wES.S0 0 q.1 q.2) = true := by decide +kernel

theorem eM3_edge : edgeOk2 [] eM3 eB3 10 wEM3.S1 [] = true := by decide +kernel

theorem eM3_within : writesWithin wEM3.S1 [] = true := by decide +kernel

theorem eB3_regs : wEB3.S0.reg .rsp = some (.ptr 0 0) ∧ wEB3.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem eB3_call : callOk2 [] [(.rax, 48)] [] eB3 eM4 11 wEB3.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eB3_writes : (recsEL.all fun q => untouched wEB3.S0 0 q.1 q.2) = true := by decide +kernel

theorem eM4_edge : edgeOk2 [] eM4 eB4 11 wEM4.S1 [] = true := by decide +kernel

theorem eM4_within : writesWithin wEM4.S1 [] = true := by decide +kernel

theorem eB4_regs : wEB4.S0.reg .rsp = some (.ptr 0 0) ∧ wEB4.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem eB4_call : callOk2 [] [(.rax, 49)] [] eB4 eM5 12 wEB4.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem eB4_writes : (recsEL.all fun q => untouched wEB4.S0 0 q.1 q.2) = true := by decide +kernel

theorem eM5_edge : edgeOk2 [] eM5 eB5 12 wEM5.S1 [] = true := by decide +kernel

theorem eM5_within : writesWithin wEM5.S1 [] = true := by decide +kernel

theorem eB5_edge : edgeOk2 [] eB5 eD1 11 wEB5.S0 limE1 = true := by decide +kernel

theorem eB5_within : writesWithin wEB5.S0 limE1 = true := by decide +kernel

theorem eB5_inline :
    (formW 280 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 33]).all (hasWord eB5 wEB5.S0) = true := by
  decide +kernel

theorem eB5_len : wroteLen wEB5.S0 12 = true := by decide +kernel

theorem eB5_writes : (recsEL.all fun q => untouched wEB5.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem eD1_regs : wED1.S0.reg .rsp = some (.ptr 0 0) ∧ wED1.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem eD1_call : callOk2 [] [(.rax, 48)] [] eD1 eM6 11 wED1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eD1_writes : (recsEL.all fun q => untouched wED1.S0 0 q.1 q.2) = true := by decide +kernel

theorem eD1_moved : ([280].all fun o => movedOk wED1.S0 o o) = true := by decide +kernel

theorem eM6_edge : edgeOk2 [] eM6 eB6 11 wEM6.S1 [] = true := by decide +kernel

theorem eM6_within : writesWithin wEM6.S1 [] = true := by decide +kernel

theorem eB6_regs : wEB6.S0.reg .rsp = some (.ptr 0 0) ∧ wEB6.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem eB6_call : callOk2 [] [(.rax, 49)] [] eB6 eM7 12 wEB6.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem eB6_writes : (recsEL.all fun q => untouched wEB6.S0 0 q.1 q.2) = true := by decide +kernel

theorem eB6_moved : ([280].all fun o => movedOk wEB6.S0 o o) = true := by decide +kernel

theorem eM7_edge : edgeOk2 [] eM7 eB7 12 wEM7.S1 [] = true := by decide +kernel

theorem eM7_within : writesWithin wEM7.S1 [] = true := by decide +kernel

theorem eB7_edge : edgeOk2 [] eB7 eD2 11 wEB7.S0 limE1 = true := by decide +kernel

theorem eB7_within : writesWithin wEB7.S0 limE1 = true := by decide +kernel

theorem eB7_inline :
    (formW 200 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 36]).all (hasWord eB7 wEB7.S0) = true := by
  decide +kernel

theorem eB7_len : wroteLen wEB7.S0 12 = true := by decide +kernel

theorem eB7_writes : ((recsEL ++ [(280, 24)]).all fun q => untouched wEB7.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem eD2_regs : wED2.S0.reg .rsp = some (.ptr 0 0) ∧ wED2.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem eD2_call : callOk2 [] [(.rax, 48)] [] eD2 eM8 11 wED2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eD2_writes : (recsEL.all fun q => untouched wED2.S0 0 q.1 q.2) = true := by decide +kernel

theorem eD2_moved : ([280, 200].all fun o => movedOk wED2.S0 o o) = true := by decide +kernel

theorem eM8_edge : edgeOk2 [] eM8 eB8 11 wEM8.S1 [] = true := by decide +kernel

theorem eM8_within : writesWithin wEM8.S1 [] = true := by decide +kernel

theorem eB8_regs : wEB8.S0.reg .rsp = some (.ptr 0 0) ∧ wEB8.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem eB8_call : callOk2 [] [(.rax, 49)] [] eB8 eM9 12 wEB8.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem eB8_writes : (recsEL.all fun q => untouched wEB8.S0 0 q.1 q.2) = true := by decide +kernel

theorem eB8_moved : ([280, 200].all fun o => movedOk wEB8.S0 o o) = true := by decide +kernel

theorem eM9_edge : edgeOk2 [] eM9 eB9 12 wEM9.S1 [] = true := by decide +kernel

theorem eM9_within : writesWithin wEM9.S1 [] = true := by decide +kernel

theorem eB9_edge : edgeOk2 [] eB9 eD3 11 wEB9.S0 limE1 = true := by decide +kernel

theorem eB9_within : writesWithin wEB9.S0 limE1 = true := by decide +kernel

theorem eB9_inline :
    (formW 920 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 37]).all (hasWord eB9 wEB9.S0) = true := by
  decide +kernel

theorem eB9_len : wroteLen wEB9.S0 12 = true := by decide +kernel

theorem eB9_writes : ((recsEL ++ [(280, 24), (200, 24)]).all fun q => untouched wEB9.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem eD3_regs : wED3.S0.reg .rsp = some (.ptr 0 0) ∧ wED3.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem eD3_call : callOk2 [] [(.rax, 48)] [] eD3 eM10 11 wED3.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eD3_writes : (recsEL.all fun q => untouched wED3.S0 0 q.1 q.2) = true := by decide +kernel

theorem eD3_moved : ([280, 200, 920].all fun o => movedOk wED3.S0 o o) = true := by decide +kernel

theorem eM10_edge : edgeOk2 [] eM10 eB10 11 wEM10.S1 [] = true := by decide +kernel

theorem eM10_within : writesWithin wEM10.S1 [] = true := by decide +kernel

theorem eB10_regs : wEB10.S0.reg .rsp = some (.ptr 0 0) ∧ wEB10.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem eB10_call : callOk2 [] [(.rax, 49)] [] eB10 eM11 12 wEB10.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem eB10_writes : (recsEL.all fun q => untouched wEB10.S0 0 q.1 q.2) = true := by decide +kernel

theorem eB10_moved : ([280, 200, 920].all fun o => movedOk wEB10.S0 o o) = true := by decide +kernel

theorem eM11_edge : edgeOk2 [] eM11 eB11 12 wEM11.S1 [] = true := by decide +kernel

theorem eM11_within : writesWithin wEM11.S1 [] = true := by decide +kernel

theorem eB11_edge : edgeOk2 [] eB11 eD4 11 wEB11.S0 limE1 = true := by decide +kernel

theorem eB11_within : writesWithin wEB11.S0 limE1 = true := by decide +kernel

theorem eB11_inline :
    (formW 408 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.var 38]).all (hasWord eB11 wEB11.S0) = true := by
  decide +kernel

theorem eB11_len : wroteLen wEB11.S0 12 = true := by decide +kernel

theorem eB11_writes :
    ((recsEL ++ [(280, 24), (200, 24), (920, 24)]).all fun q => untouched wEB11.S0 0 q.1 q.2) = true := by
  decide +kernel

theorem eD4_regs : wED4.S0.reg .rsp = some (.ptr 0 0) ∧ wED4.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem eD4_call : callOk2 [] [(.rax, 49)] [] eD4 eM12 11 wED4.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eD4_writes : (recsEL.all fun q => untouched wED4.S0 0 q.1 q.2) = true := by decide +kernel

theorem eD4_moved : ([280, 200, 920, 408].all fun o => movedOk wED4.S0 o o) = true := by decide +kernel

theorem eM12_edge : edgeOk2 [] eM12 eB12 11 wEM12.S1 [] = true := by decide +kernel

theorem eM12_within : writesWithin wEM12.S1 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
