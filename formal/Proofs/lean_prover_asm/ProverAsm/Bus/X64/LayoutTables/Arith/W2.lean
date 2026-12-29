module

public import ProverAsm.Bus.X64.LayoutTables.Arith.W1
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W1
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Inline

/-!
# `flushes_arith`'s walks: `Flushes::default()` and `col(pc, 1)`

The walk from `c3`: `Flushes::default()` at the frame's 424, then `col(pc, 1)` into the frame's 144.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (flWAt wroteAll)

set_option Elab.async false

@[expose] public section

sym_walk wC3 := run code jt cutsA c3.i c3.S

/-- `col(pc, 1)`'s arguments: RDI the frame's 144, RSI `pc` (ghost 31), RDX `1`. -/
theorem c3_regs : wC3.S0.reg .rsp = some (.ptr 0 0) ∧ wC3.S0.reg .rdi = some (.ptr 0 144) ∧
    wC3.S0.reg .rsi = some (.var 31) ∧ wC3.S0.reg .rdx = some (.lit 1) := by
  decide +kernel

/-- `Flushes::default()`: the leaf writes its six words at the frame's 424. -/
theorem c3_fl : wroteAll wC3.S0 (flWAt 424) = true := by decide +kernel

/-- **`col(pc, 1)`**, from `c3` to `c4`. -/
theorem c3_call : callOk2 [] [] [] c3 c4 9 wC3.S0 [(0, 0, 688)] [(0, 144, 168)] [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
