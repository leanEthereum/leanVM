module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public import ProverAsm.Bus.X64.LayoutTables.Arith.W7
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W7

/-!
# `flushes_arith`'s walks: the multiply loop, lane 1

Lane 1's walks, as lane 0's (`W7`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen minV maxV)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe freeOk)

set_option Elab.async false

@[expose] public section

/-! ## Lane 1 -/
sym_walk wLH1 := run code jt cutsA (lh 1).i (lh 1).S
theorem lh1_regs : wLH1.S0.reg .rsp = some (.ptr 0 0) ∧ wLH1.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem lh1_call : callOk2 [] [(.rax, 50)] [] (lh 1) (mA 1 0) 9 wLH1.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem lh1_writes : ([(424, 48), (144, 24)].all fun q => untouched wLH1.S0 0 q.1 q.2) = true := by decide +kernel

/-! ### Term 0: `prod(va[0], vb[1], 0)` -/
sym_walk wMA10 := run code jt cutsA (mA 1 0).i (mA 1 0).S
sym_walk wKA10 := run code jt cutsA (kA 1 0).i (kA 1 0).S
sym_walk wMB10 := run code jt cutsA (mB 1 0).i (mB 1 0).S
sym_walk wKB10 := run code jt cutsA (kB 1 0).i (kB 1 0).S
sym_walk wAS10 := run code jt cutsA (aS 1 0).i (aS 1 0).S
sym_walk wFK10 := run code jt cutsA (fK 1 0).i (fK 1 0).S
sym_walk wNX10 := run code jt cutsA (nx 1 0).i (nx 1 0).S
theorem mA10_edge : edgeOk2 [] (mA 1 0) (kA 1 0) 9 wMA10.S1 [] = true := by decide +kernel
theorem mA10_within : writesWithin wMA10.S1 [] = true := by decide +kernel
theorem kA10_regs : wKA10.S0.reg .rsp = some (.ptr 0 0) ∧ wKA10.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA10_call : callOk2 [(55, minV 44 40), (56, maxV 44 40)] [(.rax, 51)] [] (kA 1 0) (mB 1 0) 10
    wKA10.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA10_writes : ([(424, 48), (144, 24)].all fun q => untouched wKA10.S0 0 q.1 q.2) = true := by decide +kernel
theorem mB10_edge : edgeOk2 [] (mB 1 0) (kB 1 0) 10 wMB10.S1 [] = true := by decide +kernel
theorem mB10_within : writesWithin wMB10.S1 [] = true := by decide +kernel
theorem kB10_regs : wKB10.S0.reg .rsp = some (.ptr 0 0) ∧ wKB10.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB10.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB10_call : callOk2 [] [] accM (kB 1 0) (aS 1 0) 11 wKB10.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB10_un : ([(424, 48)].all fun q => untouched wKB10.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB10_mv : ([144].all fun o => movedRe (kB 1 0) wKB10.S0 o o) = true := by decide +kernel
theorem kB10_inline : (prodW1.all (hasWord (kB 1 0) wKB10.S0)) = true := by decide +kernel
theorem kB10_len : wroteLen wKB10.S0 10 = true := by decide +kernel
theorem kB10_acc0 : (acc0W.all (hasWord (kB 1 0) wKB10.S0)) = true := by decide +kernel
theorem aS10_regs : wAS10.S1.reg .rsp = some (.ptr 0 0) ∧ wAS10.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS10_call : callOk2 [] [] [] (aS 1 0) (fK 1 0) 10 wAS10.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS10_free : freeOk [] (aS 1 0) (fK 1 0) 10 wAS10.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS10_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wAS10.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK10_regs : wFK10.S0.reg .rsp = some (.ptr 0 0) ∧ wFK10.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK10_call : callOk2 [] [] [] (fK 1 0) (nx 1 0) 9 wFK10.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK10_free : freeOk [] (fK 1 0) (nx 1 0) 9 wFK10.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK10_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wFK10.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx10_regs : wNX10.S0.reg .rsp = some (.ptr 0 0) ∧ wNX10.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx10_call : callOk2 [] [(.rax, 50)] [] (nx 1 0) (mA 1 1) 9 wNX10.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx10_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wNX10.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 1: `prod(va[1], vb[0], 0)` -/
sym_walk wMA11 := run code jt cutsA (mA 1 1).i (mA 1 1).S
sym_walk wKA11 := run code jt cutsA (kA 1 1).i (kA 1 1).S
sym_walk wMB11 := run code jt cutsA (mB 1 1).i (mB 1 1).S
sym_walk wKB11 := run code jt cutsA (kB 1 1).i (kB 1 1).S
sym_walk wAS11 := run code jt cutsA (aS 1 1).i (aS 1 1).S
sym_walk wFK11 := run code jt cutsA (fK 1 1).i (fK 1 1).S
sym_walk wNX11 := run code jt cutsA (nx 1 1).i (nx 1 1).S
theorem mA11_edge : edgeOk2 [] (mA 1 1) (kA 1 1) 9 wMA11.S1 [] = true := by decide +kernel
theorem mA11_within : writesWithin wMA11.S1 [] = true := by decide +kernel
theorem kA11_regs : wKA11.S0.reg .rsp = some (.ptr 0 0) ∧ wKA11.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA11_call : callOk2 [(55, minV 43 41), (56, maxV 43 41)] [(.rax, 51)] [] (kA 1 1) (mB 1 1) 10
    wKA11.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA11_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wKA11.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB11_edge : edgeOk2 [] (mB 1 1) (kB 1 1) 10 wMB11.S1 [] = true := by decide +kernel
theorem mB11_within : writesWithin wMB11.S1 [] = true := by decide +kernel
theorem kB11_regs : wKB11.S0.reg .rsp = some (.ptr 0 0) ∧ wKB11.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB11.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB11_call : callOk2 [] [] accM (kB 1 1) (aS 1 1) 11 wKB11.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB11_un : ([(424, 48)].all fun q => untouched wKB11.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB11_mv : ([144, 40].all fun o => movedRe (kB 1 1) wKB11.S0 o o) = true := by decide +kernel
theorem kB11_inline : (prodW1.all (hasWord (kB 1 1) wKB11.S0)) = true := by decide +kernel
theorem kB11_len : wroteLen wKB11.S0 10 = true := by decide +kernel
theorem aS11_regs : wAS11.S1.reg .rsp = some (.ptr 0 0) ∧ wAS11.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS11_call : callOk2 [] [] [] (aS 1 1) (fK 1 1) 10 wAS11.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS11_free : freeOk [] (aS 1 1) (fK 1 1) 10 wAS11.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS11_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wAS11.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK11_regs : wFK11.S0.reg .rsp = some (.ptr 0 0) ∧ wFK11.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK11_call : callOk2 [] [] [] (fK 1 1) (nx 1 1) 9 wFK11.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK11_free : freeOk [] (fK 1 1) (nx 1 1) 9 wFK11.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK11_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wFK11.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx11_regs : wNX11.S0.reg .rsp = some (.ptr 0 0) ∧ wNX11.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx11_call : callOk2 [] [(.rax, 50)] [] (nx 1 1) (mA 1 2) 9 wNX11.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx11_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wNX11.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 2: `prod(va[1], vb[2], 0)` -/
sym_walk wMA12 := run code jt cutsA (mA 1 2).i (mA 1 2).S
sym_walk wKA12 := run code jt cutsA (kA 1 2).i (kA 1 2).S
sym_walk wMB12 := run code jt cutsA (mB 1 2).i (mB 1 2).S
sym_walk wKB12 := run code jt cutsA (kB 1 2).i (kB 1 2).S
sym_walk wAS12 := run code jt cutsA (aS 1 2).i (aS 1 2).S
sym_walk wFK12 := run code jt cutsA (fK 1 2).i (fK 1 2).S
sym_walk wNX12 := run code jt cutsA (nx 1 2).i (nx 1 2).S
theorem mA12_edge : edgeOk2 [] (mA 1 2) (kA 1 2) 9 wMA12.S1 [] = true := by decide +kernel
theorem mA12_within : writesWithin wMA12.S1 [] = true := by decide +kernel
theorem kA12_regs : wKA12.S0.reg .rsp = some (.ptr 0 0) ∧ wKA12.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA12_call : callOk2 [(55, minV 45 41), (56, maxV 45 41)] [(.rax, 51)] [] (kA 1 2) (mB 1 2) 10
    wKA12.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA12_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wKA12.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB12_edge : edgeOk2 [] (mB 1 2) (kB 1 2) 10 wMB12.S1 [] = true := by decide +kernel
theorem mB12_within : writesWithin wMB12.S1 [] = true := by decide +kernel
theorem kB12_regs : wKB12.S0.reg .rsp = some (.ptr 0 0) ∧ wKB12.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB12.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB12_call : callOk2 [] [] accM (kB 1 2) (aS 1 2) 11 wKB12.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB12_un : ([(424, 48)].all fun q => untouched wKB12.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB12_mv : ([144, 40].all fun o => movedRe (kB 1 2) wKB12.S0 o o) = true := by decide +kernel
theorem kB12_inline : (prodW1.all (hasWord (kB 1 2) wKB12.S0)) = true := by decide +kernel
theorem kB12_len : wroteLen wKB12.S0 10 = true := by decide +kernel
theorem aS12_regs : wAS12.S1.reg .rsp = some (.ptr 0 0) ∧ wAS12.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS12_call : callOk2 [] [] [] (aS 1 2) (fK 1 2) 10 wAS12.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS12_free : freeOk [] (aS 1 2) (fK 1 2) 10 wAS12.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS12_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wAS12.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK12_regs : wFK12.S0.reg .rsp = some (.ptr 0 0) ∧ wFK12.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK12_call : callOk2 [] [] [] (fK 1 2) (nx 1 2) 9 wFK12.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK12_free : freeOk [] (fK 1 2) (nx 1 2) 9 wFK12.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK12_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wFK12.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx12_regs : wNX12.S0.reg .rsp = some (.ptr 0 0) ∧ wNX12.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx12_call : callOk2 [] [(.rax, 50)] [] (nx 1 2) (mA 1 3) 9 wNX12.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx12_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wNX12.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 3: `prod(va[2], vb[1], 0)` -/
sym_walk wMA13 := run code jt cutsA (mA 1 3).i (mA 1 3).S
sym_walk wKA13 := run code jt cutsA (kA 1 3).i (kA 1 3).S
sym_walk wMB13 := run code jt cutsA (mB 1 3).i (mB 1 3).S
sym_walk wKB13 := run code jt cutsA (kB 1 3).i (kB 1 3).S
sym_walk wAS13 := run code jt cutsA (aS 1 3).i (aS 1 3).S
sym_walk wFK13 := run code jt cutsA (fK 1 3).i (fK 1 3).S
sym_walk wNX13 := run code jt cutsA (nx 1 3).i (nx 1 3).S
theorem mA13_edge : edgeOk2 [] (mA 1 3) (kA 1 3) 9 wMA13.S1 [] = true := by decide +kernel
theorem mA13_within : writesWithin wMA13.S1 [] = true := by decide +kernel
theorem kA13_regs : wKA13.S0.reg .rsp = some (.ptr 0 0) ∧ wKA13.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA13_call : callOk2 [(55, minV 44 42), (56, maxV 44 42)] [(.rax, 51)] [] (kA 1 3) (mB 1 3) 10
    wKA13.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA13_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wKA13.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB13_edge : edgeOk2 [] (mB 1 3) (kB 1 3) 10 wMB13.S1 [] = true := by decide +kernel
theorem mB13_within : writesWithin wMB13.S1 [] = true := by decide +kernel
theorem kB13_regs : wKB13.S0.reg .rsp = some (.ptr 0 0) ∧ wKB13.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB13.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB13_call : callOk2 [] [] accM (kB 1 3) (aS 1 3) 11 wKB13.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB13_un : ([(424, 48)].all fun q => untouched wKB13.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB13_mv : ([144, 40].all fun o => movedRe (kB 1 3) wKB13.S0 o o) = true := by decide +kernel
theorem kB13_inline : (prodW1.all (hasWord (kB 1 3) wKB13.S0)) = true := by decide +kernel
theorem kB13_len : wroteLen wKB13.S0 10 = true := by decide +kernel
theorem aS13_regs : wAS13.S1.reg .rsp = some (.ptr 0 0) ∧ wAS13.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS13_call : callOk2 [] [] [] (aS 1 3) (fK 1 3) 10 wAS13.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS13_free : freeOk [] (aS 1 3) (fK 1 3) 10 wAS13.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS13_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wAS13.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK13_regs : wFK13.S0.reg .rsp = some (.ptr 0 0) ∧ wFK13.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK13_call : callOk2 [] [] [] (fK 1 3) (nx 1 3) 9 wFK13.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK13_free : freeOk [] (fK 1 3) (nx 1 3) 9 wFK13.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK13_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wFK13.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx13_regs : wNX13.S0.reg .rsp = some (.ptr 0 0) ∧ wNX13.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx13_call : callOk2 [] [(.rax, 50)] [] (nx 1 3) (mA 1 4) 9 wNX13.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx13_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wNX13.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 4: `prod(va[2], vb[2], 0)` -/
sym_walk wMA14 := run code jt cutsA (mA 1 4).i (mA 1 4).S
sym_walk wKA14 := run code jt cutsA (kA 1 4).i (kA 1 4).S
sym_walk wMB14 := run code jt cutsA (mB 1 4).i (mB 1 4).S
sym_walk wKB14 := run code jt cutsA (kB 1 4).i (kB 1 4).S
sym_walk wAS14 := run code jt cutsA (aS 1 4).i (aS 1 4).S
sym_walk wFK14 := run code jt cutsA (fK 1 4).i (fK 1 4).S
sym_walk wNX14 := run code jt cutsA (nx 1 4).i (nx 1 4).S
theorem mA14_edge : edgeOk2 [] (mA 1 4) (kA 1 4) 9 wMA14.S1 [] = true := by decide +kernel
theorem mA14_within : writesWithin wMA14.S1 [] = true := by decide +kernel
theorem kA14_regs : wKA14.S0.reg .rsp = some (.ptr 0 0) ∧ wKA14.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA14_call : callOk2 [(55, minV 45 42), (56, maxV 45 42)] [(.rax, 51)] [] (kA 1 4) (mB 1 4) 10
    wKA14.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA14_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wKA14.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB14_edge : edgeOk2 [] (mB 1 4) (kB 1 4) 10 wMB14.S1 [] = true := by decide +kernel
theorem mB14_within : writesWithin wMB14.S1 [] = true := by decide +kernel
theorem kB14_regs : wKB14.S0.reg .rsp = some (.ptr 0 0) ∧ wKB14.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB14.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB14_call : callOk2 [] [] accM (kB 1 4) (aS 1 4) 11 wKB14.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB14_un : ([(424, 48)].all fun q => untouched wKB14.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB14_mv : ([144, 40].all fun o => movedRe (kB 1 4) wKB14.S0 o o) = true := by decide +kernel
theorem kB14_inline : (prodW1.all (hasWord (kB 1 4) wKB14.S0)) = true := by decide +kernel
theorem kB14_len : wroteLen wKB14.S0 10 = true := by decide +kernel
theorem aS14_regs : wAS14.S1.reg .rsp = some (.ptr 0 0) ∧ wAS14.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS14_call : callOk2 [] [] [] (aS 1 4) (fK 1 4) 10 wAS14.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS14_free : freeOk [] (aS 1 4) (fK 1 4) 10 wAS14.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS14_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wAS14.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK14_regs : wFK14.S0.reg .rsp = some (.ptr 0 0) ∧ wFK14.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK14_call : callOk2 [] [] [] (fK 1 4) (nx 1 4) 9 wFK14.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK14_free : freeOk [] (fK 1 4) (nx 1 4) 9 wFK14.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK14_writes : ([(424, 48), (144, 24), (40, 24)].all fun q => untouched wFK14.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx14_edge : edgeOk2 [] (nx 1 4) (lh 2) 9 wNX14.S0 [(0, 0, 688)] = true := by decide +kernel
theorem nx14_within : writesWithin wNX14.S0 [(0, 0, 688)] = true := by decide +kernel
theorem nx14_moved : ([144, 40].all fun o => movedRe (nx 1 4) wNX14.S0 o (ρL 1 o)) = true := by
  decide +kernel
theorem nx14_writes : ([(424, 48)].all fun q => untouched wNX14.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
