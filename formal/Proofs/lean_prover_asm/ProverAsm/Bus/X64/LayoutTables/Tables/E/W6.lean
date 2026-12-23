module

public import ProverAsm.Bus.X64.LayoutTables.Tables.E.W4

/-!
# `tables`' phase E: the walk from `eD5`, `memory_cols`
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wED5 := run code jt cutsE eD5.i eD5.S

/-- `memory_cols`' arguments: RDI SET's `Flushes` (the frame's 88), RSI the address (the frame's 408), RDX `cnt`,
RCX the columns `k` (the frame's 24), R8 their number `3`. -/
theorem eD5_regs : wED5.S0.reg .rsp = some (.ptr 0 0) ∧ wED5.S0.reg .rdi = some (.ptr 0 88) ∧
    wED5.S0.reg .rsi = some (.ptr 0 408) ∧ wED5.S0.reg .rdx = some (.var 34) ∧
    wED5.S0.reg .rcx = some (.ptr 0 24) ∧ wED5.S0.reg .r8 = some (.lit 3) := by
  decide +kernel

/-- **`memory_cols`**, from `eD5` to `eMC`. -/
theorem eD5_call : callOk2 [] [] [] eD5 eMC 10 wED5.S0 [(0, 0, 2064)]
    ([(88, 48), (408, 24), (24, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

/-- The address's height word, `0`; the columns `k` at the frame's 24. -/
theorem eD5_words : (([⟨0, 416, 8, .lit 0⟩] : List Write) ++ colsW 24 3 36).all (hasWord eD5 wED5.S0) = true := by
  decide +kernel

theorem eD5_writes : ((recsEL ++ [(408, 24)]).all fun q => untouched wED5.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
