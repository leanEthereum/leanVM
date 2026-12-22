module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase G: the walks from `gP`

`<Form as Add>::add` of the two `prod`s, `col(pc, 1)`, ...: each walk's leaves and their checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wGP := run code jt cutsG gP.i gP.S

sym_walk wGA1 := run code jt cutsG gA1.i gA1.S

sym_walk wGL1 := run code jt cutsG gL1.i gL1.S

/-! ## `prod(b, v_pc, 0) + prod(b, pc, 1)` -/

/-- `add`'s arguments: RDI the result (the frame's 24), RSI and RDX the two `prod`s (the frame's 200 and 408). -/
theorem gP_regs : wGP.S0.reg .rsp = some (.ptr 0 0) ∧ wGP.S0.reg .rdi = some (.ptr 0 24) ∧
    wGP.S0.reg .rsi = some (.ptr 0 200) ∧ wGP.S0.reg .rdx = some (.ptr 0 408) := by
  decide +kernel

/-- **`<Form as Add>::add`**, from `gP` to `gA1`: it writes the three forms' 24 bytes. -/
theorem gP_call : callOk2 [] [] [] gP gA1 10 wGP.S0 [(0, 0, 2064)]
    ([(24, 24), (200, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gP_writes :
    ((recsT ++ [(872, 24), (280, 48), (200, 24), (408, 24)]).all fun q => untouched wGP.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `col(pc, 1)` -/

/-- `col`'s arguments: RDI the frame's 408, RSI `pc`, RDX `1`. -/
theorem gA1_regs : wGA1.S0.reg .rsp = some (.ptr 0 0) ∧ wGA1.S0.reg .rdi = some (.ptr 0 408) ∧
    wGA1.S0.reg .rsi = some (.var 31) ∧ wGA1.S0.reg .rdx = some (.lit 1) := by
  decide +kernel

/-- **`col(pc, 1)`**, from `gA1` to `gL1`. -/
theorem gA1_call : callOk2 [] [] [] gA1 gL1 10 wGA1.S0 [(0, 0, 2064)] [(0, 408, 432)] [] = true := by
  decide +kernel

theorem gA1_writes :
    ((recsT ++ [(872, 24), (280, 48), (24, 24)]).all fun q => untouched wGA1.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `prod(b, v_pc, 0) + prod(b, pc, 1) + col(pc, 1)` -/

/-- `add`'s arguments: RDI the result (the frame's 56), RSI and RDX the two forms (the frame's 24 and 408). -/
theorem gL1_regs : wGL1.S0.reg .rsp = some (.ptr 0 0) ∧ wGL1.S0.reg .rdi = some (.ptr 0 56) ∧
    wGL1.S0.reg .rsi = some (.ptr 0 24) ∧ wGL1.S0.reg .rdx = some (.ptr 0 408) := by
  decide +kernel

/-- **`<Form as Add>::add`**, from `gL1` to `gA2`. -/
theorem gL1_call : callOk2 [] [] [] gL1 gA2 10 wGL1.S0 [(0, 0, 2064)]
    ([(56, 24), (24, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem gL1_writes :
    ((recsT ++ [(872, 24), (280, 48), (24, 24), (408, 24)]).all fun q => untouched wGL1.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
