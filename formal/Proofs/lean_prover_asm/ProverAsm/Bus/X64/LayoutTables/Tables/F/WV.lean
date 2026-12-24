module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsV
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsV
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WUd
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `tables`' phase F: the walks of `memory`, the second `memory_cols` and the stores' drop (`fMC1` to `fDr`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wVMC1 := run code jt cutsV fMC1.i fMC1.S

sym_walk wVM14 := run code jt cutsV fM14.i fM14.S

sym_walk wVB14 := run code jt cutsV fB14.i fB14.S

sym_walk wVM15 := run code jt cutsV fM15.i fM15.S

sym_walk wVB15 := run code jt cutsV fB15.i fB15.S

sym_walk wVD15 := run code jt cutsV fD15.i fD15.S

sym_walk wVMM := run code jt cutsV fMM.i fMM.S

sym_walk wVM16 := run code jt cutsV fM16.i fM16.S

sym_walk wVB16 := run code jt cutsV fB16.i fB16.S

sym_walk wVM17 := run code jt cutsV fM17.i fM17.S

sym_walk wVB17 := run code jt cutsV fB17.i fB17.S

sym_walk wVD17 := run code jt cutsV fD17.i fD17.S

sym_walk wVMC2 := run code jt cutsV fMC2.i fMC2.S

/-! ## `memory` -/

theorem fMC1_regs : wVMC1.S0.reg .rsp = some (.ptr 0 0) ∧ wVMC1.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `fMC1` to `fM14`. -/
theorem fMC1_call : callOk2 [] [(.rax, 48)] [] fMC1 fM14 10 wVMC1.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem fMC1_writes : (recsFL.all fun q => untouched wVMC1.S0 0 q.1 q.2) = true := by decide +kernel

theorem fMC1_moved : ([88, 112, 136].all fun o => movedOk wVMC1.S0 o o) = true := by decide +kernel

theorem fM14_edge : edgeOk2 [] fM14 fB14 10 wVM14.S1 [] = true := by decide +kernel

theorem fM14_within : writesWithin wVM14.S1 [] = true := by decide +kernel

theorem fB14_regs : wVB14.S0.reg .rsp = some (.ptr 0 0) ∧ wVB14.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `fB14` to `fM15`, the key `[3, 7]` written. -/
theorem fB14_call : callOk2 [] [(.rax, 49)] [] fB14 fM15 11 wVB14.S0 [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem fB14_writes : (recsFL.all fun q => untouched wVB14.S0 0 q.1 q.2) = true := by decide +kernel

theorem fB14_moved : ([88, 112, 136].all fun o => movedOk wVB14.S0 o o) = true := by decide +kernel

theorem fM15_edge : edgeOk2 [] fM15 fB15 11 wVM15.S1 [] = true := by decide +kernel

theorem fM15_within : writesWithin wVM15.S1 [] = true := by decide +kernel

/-- **`prod(3, 7, 0)` a record at the frame's 200**, from `fB15` to `fD15`, which drops regions 10 and 11. -/
theorem fB15_edge : edgeOk2 [] fB15 fD15 10 wVB15.S0 limF = true := by decide +kernel

theorem fB15_within : writesWithin wVB15.S0 limF = true := by decide +kernel

theorem fB15_cov : (fB15.dirty ++ limF).all (coveredP [] [] fB15 fD15 10) = true := by decide +kernel

theorem fB15_inline :
    (formW 200 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.lit 3, .lit 7]).all (hasWord fB15 wVB15.S0) = true := by
  decide +kernel

theorem fB15_len : wroteLen wVB15.S0 11 = true := by decide +kernel

theorem fB15_writes : (recsU.all fun q => untouched wVB15.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory`'s arguments: RDI the `Flushes` (the frame's 408), RSI the address (the frame's 200), RCX the stores
(the frame's 88), RDX `cnt_target` (ghost 32). -/
theorem fD15_regs : wVD15.S0.reg .rsp = some (.ptr 0 0) ∧ wVD15.S0.reg .rdi = some (.ptr 0 408) ∧
    wVD15.S0.reg .rsi = some (.ptr 0 200) ∧ wVD15.S0.reg .rdx = some (.var 32) ∧
    wVD15.S0.reg .rcx = some (.ptr 0 88) := by
  decide +kernel

/-- **`memory`**, from `fD15` to `fMM`. -/
theorem fD15_call : callOk2 [] [] [] fD15 fMM 10 wVD15.S0 [(0, 0, 2064)]
    ([(408, 48), (200, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

/-- The address's height word, `0`. -/
theorem fD15_ht : hasWord fD15 wVD15.S0 ⟨0, 208, 8, .lit 0⟩ = true := by decide +kernel

theorem fD15_writes : ((recsU ++ [(200, 24)]).all fun q => untouched wVD15.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## The second `memory_cols` -/

theorem fMM_regs : wVMM.S0.reg .rsp = some (.ptr 0 0) ∧ wVMM.S0.reg .rdi = some (.lit 16) := by decide +kernel

/-- **`malloc(16)`**, from `fMM` to `fM16`. -/
theorem fMM_call : callOk2 [] [(.rax, 48)] [] fMM fM16 10 wVMM.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem fMM_writes : (recsFL.all fun q => untouched wVMM.S0 0 q.1 q.2) = true := by decide +kernel

theorem fMM_moved : ([88, 112, 136].all fun o => movedOk wVMM.S0 o o) = true := by decide +kernel

theorem fM16_edge : edgeOk2 [] fM16 fB16 10 wVM16.S1 [] = true := by decide +kernel

theorem fM16_within : writesWithin wVM16.S1 [] = true := by decide +kernel

theorem fB16_regs : wVB16.S0.reg .rsp = some (.ptr 0 0) ∧ wVB16.S0.reg .rdi = some (.lit 544) := by decide +kernel

/-- **`malloc(544)`**, from `fB16` to `fM17`, the key `[1, 4]` written. -/
theorem fB16_call : callOk2 [] [(.rax, 49)] [] fB16 fM17 11 wVB16.S0 [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem fB16_writes : (recsFL.all fun q => untouched wVB16.S0 0 q.1 q.2) = true := by decide +kernel

theorem fB16_moved : ([88, 112, 136].all fun o => movedOk wVB16.S0 o o) = true := by decide +kernel

theorem fM17_edge : edgeOk2 [] fM17 fB17 11 wVM17.S1 [] = true := by decide +kernel

theorem fM17_within : writesWithin wVM17.S1 [] = true := by decide +kernel

/-- **`prod(1, 4, 0)` a record at the frame's 200**, from `fB17` to `fD17`, which drops regions 10 and 11. -/
theorem fB17_edge : edgeOk2 [] fB17 fD17 10 wVB17.S0 limF = true := by decide +kernel

theorem fB17_within : writesWithin wVB17.S0 limF = true := by decide +kernel

theorem fB17_cov : (fB17.dirty ++ limF).all (coveredP [] [] fB17 fD17 10) = true := by decide +kernel

theorem fB17_inline :
    (formW 200 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.lit 1, .lit 4]).all (hasWord fB17 wVB17.S0) = true := by
  decide +kernel

theorem fB17_len : wroteLen wVB17.S0 11 = true := by decide +kernel

theorem fB17_writes : (recsU.all fun q => untouched wVB17.S0 0 q.1 q.2) = true := by decide +kernel

/-- `memory_cols`' arguments: RDI the `Flushes` (the frame's 408), RSI the address (the frame's 200), RDX
`cnt_local` (ghost 33), RCX the columns `v3` (the frame's 824, ghosts 35 to 37), R8 their number `3`. -/
theorem fD17_regs : wVD17.S0.reg .rsp = some (.ptr 0 0) ∧ wVD17.S0.reg .rdi = some (.ptr 0 408) ∧
    wVD17.S0.reg .rsi = some (.ptr 0 200) ∧ wVD17.S0.reg .rdx = some (.var 33) ∧
    wVD17.S0.reg .rcx = some (.ptr 0 824) ∧ wVD17.S0.reg .r8 = some (.lit 3) := by
  decide +kernel

/-- **`memory_cols`**, from `fD17` to `fMC2`. -/
theorem fD17_call : callOk2 [] [] [] fD17 fMC2 10 wVD17.S0 [(0, 0, 2064)]
    ([(408, 48), (200, 24), (824, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

/-- The address's height word, `0`, and the columns `v3`. -/
theorem fD17_words : (⟨0, 208, 8, .lit 0⟩ :: colsW 824 3 35).all (hasWord fD17 wVD17.S0) = true := by
  decide +kernel

theorem fD17_writes : ((recsU ++ [(200, 24)]).all fun q => untouched wVD17.S0 0 q.1 q.2) = true := by
  decide +kernel


/-! ## The stores' drop -/

/-- `drop_glue::<[Form]>`'s arguments: RDI the stores (the frame's 88), RSI their number `3`. -/
theorem fMC2_regs : wVMC2.S0.reg .rsp = some (.ptr 0 0) ∧ wVMC2.S0.reg .rdi = some (.ptr 0 88) ∧
    wVMC2.S0.reg .rsi = some (.lit 3) := by
  decide +kernel

/-- **`drop_glue::<[Form]>`**, from `fMC2` to `fDr`, after the leaf moves the `Flushes` to the frame's 200. -/
theorem fMC2_call : callOk2 [] [] [] fMC2 fDr 10 wVMC2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fMC2_cov : (fMC2.dirty ++ [(0, 0, 2064)] ++ []).all (coveredP [] (exOf [] []) fMC2 fDr 10) = true := by
  decide +kernel

theorem fMC2_writes : ((recsFN ++ [(88, 24), (112, 24), (136, 24)]).all fun q => untouched wVMC2.S0 0 q.1 q.2) =
    true := by
  decide +kernel

/-- The leaf copies the `Flushes` from the frame's 408 to 200. -/
theorem fMC2_moved : movedW wVMC2.S0 408 200 6 = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
