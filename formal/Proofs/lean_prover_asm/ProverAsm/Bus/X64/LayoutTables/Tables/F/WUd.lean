module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WUc

/-!
# `tables`' phase F: the walks of the first `memory_cols` (`fBC` to `fMC1`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wUBC := run code jt cutsU fBC.i fBC.S

sym_walk wUM12 := run code jt cutsU fM12.i fM12.S

sym_walk wUB12 := run code jt cutsU fB12.i fB12.S

sym_walk wUM13 := run code jt cutsU fM13.i fM13.S

sym_walk wUB13 := run code jt cutsU fB13.i fB13.S

sym_walk wUD12 := run code jt cutsU fD12.i fD12.S

theorem fBC_regs : wUBC.S0.reg .rsp = some (.ptr 0 0) ∧ wUBC.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `fBC` to `fM12`. -/
theorem fBC_call : callOk2 [] [(.rax, 48)] [] fBC fM12 10 wUBC.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fBC_writes : (recsFL.all fun q => untouched wUBC.S0 0 q.1 q.2) = true := by decide +kernel

theorem fBC_moved : ([88, 112, 136].all fun o => movedOk wUBC.S0 o o) = true := by decide +kernel

theorem fM12_edge : edgeOk2 [] fM12 fB12 10 wUM12.S1 [] = true := by decide +kernel

theorem fM12_within : writesWithin wUM12.S1 [] = true := by decide +kernel

theorem fB12_regs : wUB12.S0.reg .rsp = some (.ptr 0 0) ∧ wUB12.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `fB12` to `fM13`, the key `[1, 2]` written. -/
theorem fB12_call : callOk2 [] [(.rax, 49)] [] fB12 fM13 11 wUB12.S0 [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem fB12_writes : (recsFL.all fun q => untouched wUB12.S0 0 q.1 q.2) = true := by decide +kernel

theorem fB12_moved : ([88, 112, 136].all fun o => movedOk wUB12.S0 o o) = true := by decide +kernel

theorem fM13_edge : edgeOk2 [] fM13 fB13 11 wUM13.S1 [] = true := by decide +kernel

theorem fM13_within : writesWithin wUM13.S1 [] = true := by decide +kernel

/-- **`prod(1, 2, 0)` a record at the frame's 200**, from `fB13` to `fD12`, which drops regions 10 and 11. -/
theorem fB13_edge : edgeOk2 [] fB13 fD12 10 wUB13.S0 limF = true := by decide +kernel

theorem fB13_within : writesWithin wUB13.S0 limF = true := by decide +kernel

theorem fB13_cov : (fB13.dirty ++ limF).all (coveredP [] [] fB13 fD12 10) = true := by decide +kernel

theorem fB13_inline :
    (formW 200 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.lit 1, .lit 2]).all (hasWord fB13 wUB13.S0) = true := by
  decide +kernel

theorem fB13_len : wroteLen wUB13.S0 11 = true := by decide +kernel

theorem fB13_writes : (recsU.all fun q => untouched wUB13.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory_cols`' arguments: RDI the `Flushes` (the frame's 408), RSI the address (the frame's 200), RDX `cnt_ptr`
(ghost 31), RCX the columns (the frame's 24, the column `7`), R8 their number `1`. -/
theorem fD12_regs : wUD12.S0.reg .rsp = some (.ptr 0 0) ∧ wUD12.S0.reg .rdi = some (.ptr 0 408) ∧
    wUD12.S0.reg .rsi = some (.ptr 0 200) ∧ wUD12.S0.reg .rdx = some (.var 31) ∧
    wUD12.S0.reg .rcx = some (.ptr 0 24) ∧ wUD12.S0.reg .r8 = some (.lit 1) ∧
    wrote wUD12.S0 0 24 (.lit 7) = true := by
  decide +kernel

/-- **`memory_cols`**, from `fD12` to `fMC1`. -/
theorem fD12_call : callOk2 [] [] [] fD12 fMC1 10 wUD12.S0 [(0, 0, 2064)]
    ([(408, 48), (200, 24), (24, 8)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

/-- The address's height word, `0`. -/
theorem fD12_ht : hasWord fD12 wUD12.S0 ⟨0, 208, 8, .lit 0⟩ = true := by decide +kernel

theorem fD12_writes : ((recsU ++ [(200, 24)]).all fun q => untouched wUD12.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
