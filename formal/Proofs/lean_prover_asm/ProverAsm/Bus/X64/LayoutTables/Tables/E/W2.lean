module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Inline
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W4

/-!
# `tables`' phase E: the walks from `eC3` to `eS`

`eC3`'s leaf writes `Flushes::default()`, then `col(pc, 1)`; `col(fp, 0)` built inline; the call to
`state_derived`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wEC3 := run code jt cutsE eC3.i eC3.S

sym_walk wEC1 := run code jt cutsE eC1.i eC1.S

sym_walk wEM1 := run code jt cutsE eM1.i eM1.S

sym_walk wEB1 := run code jt cutsE eB1.i eB1.S

sym_walk wEM2 := run code jt cutsE eM2.i eM2.S

sym_walk wEB2 := run code jt cutsE eB2.i eB2.S

sym_walk wESD := run code jt cutsE eSD.i eSD.S

/-- The frame's records once `named` has run: E's `Table`s, SET's columns at 56. -/
def recsEN : List (Nat × Nat) := recsE ++ [(56, 24)]

/-- Those and the `Flushes` at 88. -/
def recsEL : List (Nat × Nat) := recsEN ++ [(88, 48)]

/-! ## `col(pc, 1)` -/

/-- `col`'s arguments: RDI the frame's 920, RSI `pc` (RBP), RDX `1`. -/
theorem eC3_regs : wEC3.S0.reg .rsp = some (.ptr 0 0) ∧ wEC3.S0.reg .rdi = some (.ptr 0 920) ∧
    wEC3.S0.reg .rsi = some (.var 31) ∧ wEC3.S0.reg .rdx = some (.lit 1) := by
  decide +kernel

/-- **`col(pc, 1)`**, from `eC3` to `eC1`. -/
theorem eC3_call : callOk2 [] [] [] eC3 eC1 10 wEC3.S0 [(0, 0, 2064)] [(0, 920, 944)] [] = true := by decide +kernel

theorem eC3_writes : (recsEN.all fun q => untouched wEC3.S0 0 q.1 q.2) = true := by decide +kernel

/-- `Flushes::default()` at the frame's 88. -/
theorem eC3_fl : wroteAll wEC3.S0 (flWAt 88) = true := by decide +kernel

/-! ## `col(fp, 0)`, inline -/

theorem eC1_regs : wEC1.S0.reg .rsp = some (.ptr 0 0) ∧ wEC1.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem eC1_call : callOk2 [] [(.rax, 48)] [] eC1 eM1 10 wEC1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem eC1_writes : (recsEL.all fun q => untouched wEC1.S0 0 q.1 q.2) = true := by decide +kernel

theorem eC1_moved : ([920].all fun o => movedOk wEC1.S0 o o) = true := by decide +kernel

theorem eM1_edge : edgeOk2 [] eM1 eB1 10 wEM1.S1 [] = true := by decide +kernel

theorem eM1_within : writesWithin wEM1.S1 [] = true := by decide +kernel

theorem eB1_regs : wEB1.S0.reg .rsp = some (.ptr 0 0) ∧ wEB1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem eB1_call : callOk2 [] [(.rax, 49)] [] eB1 eM2 11 wEB1.S0 [(0, 0, 2064), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem eB1_writes : (recsEL.all fun q => untouched wEB1.S0 0 q.1 q.2) = true := by decide +kernel

theorem eB1_moved : ([920].all fun o => movedOk wEB1.S0 o o) = true := by decide +kernel

theorem eM2_edge : edgeOk2 [] eM2 eB2 11 wEM2.S1 [] = true := by decide +kernel

theorem eM2_within : writesWithin wEM2.S1 [] = true := by decide +kernel

/-- `col(fp, 0)` at the frame's 408. -/
theorem eB2_edge : edgeOk2 [] eB2 eSD 10 wEB2.S0 limF1 = true := by decide +kernel

theorem eB2_within : writesWithin wEB2.S0 limF1 = true := by decide +kernel

theorem eB2_inline :
    (formW 408 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 32]).all (hasWord eB2 wEB2.S0) = true := by
  decide +kernel

theorem eB2_len : wroteLen wEB2.S0 11 = true := by decide +kernel

theorem eB2_writes : ((recsEL ++ [(920, 24)]).all fun q => untouched wEB2.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `state_derived` -/

/-- `state_derived`'s arguments: RDI the `Flushes` (the frame's 88), RSI `pc` (RBP), RDX `fp` (R13), RCX the next
`pc` (920), R8 the next `fp` (408). -/
theorem eSD_regs : wESD.S0.reg .rsp = some (.ptr 0 0) ∧ wESD.S0.reg .rdi = some (.ptr 0 88) ∧
    wESD.S0.reg .rsi = some (.var 31) ∧ wESD.S0.reg .rdx = some (.var 32) ∧ wESD.S0.reg .rcx = some (.ptr 0 920) ∧
    wESD.S0.reg .r8 = some (.ptr 0 408) := by
  decide +kernel

theorem eSD_call : callOk2 [] [] [] eSD eS 10 wESD.S0 [(0, 0, 2064)]
    ([(88, 48), (920, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem eSD_writes : ((recsEL ++ [(920, 24), (408, 24)]).all fun q => untouched wESD.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
