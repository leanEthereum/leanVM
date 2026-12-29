module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public import ProverAsm.Bus.X64.LayoutTables.Arith.W8
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W8

/-!
# `flushes_arith`'s walks: the multiply loop, lane 2

Lane 2's walks, as lane 0's (`W7`); its last leaf moves the three sums to the frame's 40, 64 and 88 (`t0`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen minV maxV)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe freeOk)

set_option Elab.async false

@[expose] public section

/-! ## Lane 2 -/
sym_walk wLH2 := run code jt cutsA (lh 2).i (lh 2).S
theorem lh2_regs : wLH2.S0.reg .rsp = some (.ptr 0 0) ∧ wLH2.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem lh2_call : callOk2 [] [(.rax, 50)] [] (lh 2) (mA 2 0) 9 wLH2.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem lh2_writes : ([(424, 48), (144, 24), (168, 24)].all fun q => untouched wLH2.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 0: `prod(va[0], vb[2], 0)` -/
sym_walk wMA20 := run code jt cutsA (mA 2 0).i (mA 2 0).S
sym_walk wKA20 := run code jt cutsA (kA 2 0).i (kA 2 0).S
sym_walk wMB20 := run code jt cutsA (mB 2 0).i (mB 2 0).S
sym_walk wKB20 := run code jt cutsA (kB 2 0).i (kB 2 0).S
sym_walk wAS20 := run code jt cutsA (aS 2 0).i (aS 2 0).S
sym_walk wFK20 := run code jt cutsA (fK 2 0).i (fK 2 0).S
sym_walk wNX20 := run code jt cutsA (nx 2 0).i (nx 2 0).S
theorem mA20_edge : edgeOk2 [] (mA 2 0) (kA 2 0) 9 wMA20.S1 [] = true := by decide +kernel
theorem mA20_within : writesWithin wMA20.S1 [] = true := by decide +kernel
theorem kA20_regs : wKA20.S0.reg .rsp = some (.ptr 0 0) ∧ wKA20.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA20_call : callOk2 [(55, minV 45 40), (56, maxV 45 40)] [(.rax, 51)] [] (kA 2 0) (mB 2 0) 10
    wKA20.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA20_writes : ([(424, 48), (144, 24), (168, 24)].all fun q => untouched wKA20.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB20_edge : edgeOk2 [] (mB 2 0) (kB 2 0) 10 wMB20.S1 [] = true := by decide +kernel
theorem mB20_within : writesWithin wMB20.S1 [] = true := by decide +kernel
theorem kB20_regs : wKB20.S0.reg .rsp = some (.ptr 0 0) ∧ wKB20.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB20.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB20_call : callOk2 [] [] accM (kB 2 0) (aS 2 0) 11 wKB20.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB20_un : ([(424, 48)].all fun q => untouched wKB20.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB20_mv : ([144, 168].all fun o => movedRe (kB 2 0) wKB20.S0 o o) = true := by decide +kernel
theorem kB20_inline : (prodW1.all (hasWord (kB 2 0) wKB20.S0)) = true := by decide +kernel
theorem kB20_len : wroteLen wKB20.S0 10 = true := by decide +kernel
theorem kB20_acc0 : (acc0W.all (hasWord (kB 2 0) wKB20.S0)) = true := by decide +kernel
theorem aS20_regs : wAS20.S1.reg .rsp = some (.ptr 0 0) ∧ wAS20.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS20_call : callOk2 [] [] [] (aS 2 0) (fK 2 0) 10 wAS20.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS20_free : freeOk [] (aS 2 0) (fK 2 0) 10 wAS20.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS20_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wAS20.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK20_regs : wFK20.S0.reg .rsp = some (.ptr 0 0) ∧ wFK20.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK20_call : callOk2 [] [] [] (fK 2 0) (nx 2 0) 9 wFK20.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK20_free : freeOk [] (fK 2 0) (nx 2 0) 9 wFK20.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK20_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wFK20.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx20_regs : wNX20.S0.reg .rsp = some (.ptr 0 0) ∧ wNX20.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx20_call : callOk2 [] [(.rax, 50)] [] (nx 2 0) (mA 2 1) 9 wNX20.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx20_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wNX20.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 1: `prod(va[1], vb[1], 0)` -/
sym_walk wMA21 := run code jt cutsA (mA 2 1).i (mA 2 1).S
sym_walk wKA21 := run code jt cutsA (kA 2 1).i (kA 2 1).S
sym_walk wMB21 := run code jt cutsA (mB 2 1).i (mB 2 1).S
sym_walk wKB21 := run code jt cutsA (kB 2 1).i (kB 2 1).S
sym_walk wAS21 := run code jt cutsA (aS 2 1).i (aS 2 1).S
sym_walk wFK21 := run code jt cutsA (fK 2 1).i (fK 2 1).S
sym_walk wNX21 := run code jt cutsA (nx 2 1).i (nx 2 1).S
theorem mA21_edge : edgeOk2 [] (mA 2 1) (kA 2 1) 9 wMA21.S1 [] = true := by decide +kernel
theorem mA21_within : writesWithin wMA21.S1 [] = true := by decide +kernel
theorem kA21_regs : wKA21.S0.reg .rsp = some (.ptr 0 0) ∧ wKA21.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA21_call : callOk2 [(55, minV 44 41), (56, maxV 44 41)] [(.rax, 51)] [] (kA 2 1) (mB 2 1) 10
    wKA21.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA21_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wKA21.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB21_edge : edgeOk2 [] (mB 2 1) (kB 2 1) 10 wMB21.S1 [] = true := by decide +kernel
theorem mB21_within : writesWithin wMB21.S1 [] = true := by decide +kernel
theorem kB21_regs : wKB21.S0.reg .rsp = some (.ptr 0 0) ∧ wKB21.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB21.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB21_call : callOk2 [] [] accM (kB 2 1) (aS 2 1) 11 wKB21.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB21_un : ([(424, 48)].all fun q => untouched wKB21.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB21_mv : ([144, 168, 40].all fun o => movedRe (kB 2 1) wKB21.S0 o o) = true := by decide +kernel
theorem kB21_inline : (prodW1.all (hasWord (kB 2 1) wKB21.S0)) = true := by decide +kernel
theorem kB21_len : wroteLen wKB21.S0 10 = true := by decide +kernel
theorem aS21_regs : wAS21.S1.reg .rsp = some (.ptr 0 0) ∧ wAS21.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS21_call : callOk2 [] [] [] (aS 2 1) (fK 2 1) 10 wAS21.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS21_free : freeOk [] (aS 2 1) (fK 2 1) 10 wAS21.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS21_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wAS21.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK21_regs : wFK21.S0.reg .rsp = some (.ptr 0 0) ∧ wFK21.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK21_call : callOk2 [] [] [] (fK 2 1) (nx 2 1) 9 wFK21.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK21_free : freeOk [] (fK 2 1) (nx 2 1) 9 wFK21.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK21_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wFK21.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx21_regs : wNX21.S0.reg .rsp = some (.ptr 0 0) ∧ wNX21.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx21_call : callOk2 [] [(.rax, 50)] [] (nx 2 1) (mA 2 2) 9 wNX21.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx21_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wNX21.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 2: `prod(va[2], vb[0], 0)` -/
sym_walk wMA22 := run code jt cutsA (mA 2 2).i (mA 2 2).S
sym_walk wKA22 := run code jt cutsA (kA 2 2).i (kA 2 2).S
sym_walk wMB22 := run code jt cutsA (mB 2 2).i (mB 2 2).S
sym_walk wKB22 := run code jt cutsA (kB 2 2).i (kB 2 2).S
sym_walk wAS22 := run code jt cutsA (aS 2 2).i (aS 2 2).S
sym_walk wFK22 := run code jt cutsA (fK 2 2).i (fK 2 2).S
sym_walk wNX22 := run code jt cutsA (nx 2 2).i (nx 2 2).S
theorem mA22_edge : edgeOk2 [] (mA 2 2) (kA 2 2) 9 wMA22.S1 [] = true := by decide +kernel
theorem mA22_within : writesWithin wMA22.S1 [] = true := by decide +kernel
theorem kA22_regs : wKA22.S0.reg .rsp = some (.ptr 0 0) ∧ wKA22.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA22_call : callOk2 [(55, minV 43 42), (56, maxV 43 42)] [(.rax, 51)] [] (kA 2 2) (mB 2 2) 10
    wKA22.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA22_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wKA22.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB22_edge : edgeOk2 [] (mB 2 2) (kB 2 2) 10 wMB22.S1 [] = true := by decide +kernel
theorem mB22_within : writesWithin wMB22.S1 [] = true := by decide +kernel
theorem kB22_regs : wKB22.S0.reg .rsp = some (.ptr 0 0) ∧ wKB22.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB22.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB22_call : callOk2 [] [] accM (kB 2 2) (aS 2 2) 11 wKB22.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB22_un : ([(424, 48)].all fun q => untouched wKB22.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB22_mv : ([144, 168, 40].all fun o => movedRe (kB 2 2) wKB22.S0 o o) = true := by decide +kernel
theorem kB22_inline : (prodW1.all (hasWord (kB 2 2) wKB22.S0)) = true := by decide +kernel
theorem kB22_len : wroteLen wKB22.S0 10 = true := by decide +kernel
theorem aS22_regs : wAS22.S1.reg .rsp = some (.ptr 0 0) ∧ wAS22.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS22_call : callOk2 [] [] [] (aS 2 2) (fK 2 2) 10 wAS22.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS22_free : freeOk [] (aS 2 2) (fK 2 2) 10 wAS22.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS22_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wAS22.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK22_regs : wFK22.S0.reg .rsp = some (.ptr 0 0) ∧ wFK22.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK22_call : callOk2 [] [] [] (fK 2 2) (nx 2 2) 9 wFK22.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK22_free : freeOk [] (fK 2 2) (nx 2 2) 9 wFK22.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK22_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wFK22.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx22_regs : wNX22.S0.reg .rsp = some (.ptr 0 0) ∧ wNX22.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx22_call : callOk2 [] [(.rax, 50)] [] (nx 2 2) (mA 2 3) 9 wNX22.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx22_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wNX22.S0 0 q.1 q.2) = true :=
    by decide +kernel

/-! ### Term 3: `prod(va[2], vb[2], 0)` -/
sym_walk wMA23 := run code jt cutsA (mA 2 3).i (mA 2 3).S
sym_walk wKA23 := run code jt cutsA (kA 2 3).i (kA 2 3).S
sym_walk wMB23 := run code jt cutsA (mB 2 3).i (mB 2 3).S
sym_walk wKB23 := run code jt cutsA (kB 2 3).i (kB 2 3).S
sym_walk wAS23 := run code jt cutsA (aS 2 3).i (aS 2 3).S
sym_walk wFK23 := run code jt cutsA (fK 2 3).i (fK 2 3).S
sym_walk wNX23 := run code jt cutsA (nx 2 3).i (nx 2 3).S
theorem mA23_edge : edgeOk2 [] (mA 2 3) (kA 2 3) 9 wMA23.S1 [] = true := by decide +kernel
theorem mA23_within : writesWithin wMA23.S1 [] = true := by decide +kernel
theorem kA23_regs : wKA23.S0.reg .rsp = some (.ptr 0 0) ∧ wKA23.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA23_call : callOk2 [(55, minV 45 42), (56, maxV 45 42)] [(.rax, 51)] [] (kA 2 3) (mB 2 3) 10
    wKA23.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA23_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wKA23.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem mB23_edge : edgeOk2 [] (mB 2 3) (kB 2 3) 10 wMB23.S1 [] = true := by decide +kernel
theorem mB23_within : writesWithin wMB23.S1 [] = true := by decide +kernel
theorem kB23_regs : wKB23.S0.reg .rsp = some (.ptr 0 0) ∧ wKB23.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB23.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB23_call : callOk2 [] [] accM (kB 2 3) (aS 2 3) 11 wKB23.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB23_un : ([(424, 48)].all fun q => untouched wKB23.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB23_mv : ([144, 168, 40].all fun o => movedRe (kB 2 3) wKB23.S0 o o) = true := by decide +kernel
theorem kB23_inline : (prodW1.all (hasWord (kB 2 3) wKB23.S0)) = true := by decide +kernel
theorem kB23_len : wroteLen wKB23.S0 10 = true := by decide +kernel
theorem aS23_regs : wAS23.S1.reg .rsp = some (.ptr 0 0) ∧ wAS23.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS23_call : callOk2 [] [] [] (aS 2 3) (fK 2 3) 10 wAS23.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS23_free : freeOk [] (aS 2 3) (fK 2 3) 10 wAS23.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS23_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wAS23.S1 0 q.1 q.2) = true :=
    by decide +kernel
theorem fK23_regs : wFK23.S0.reg .rsp = some (.ptr 0 0) ∧ wFK23.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK23_call : callOk2 [] [] [] (fK 2 3) (nx 2 3) 9 wFK23.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK23_free : freeOk [] (fK 2 3) (nx 2 3) 9 wFK23.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK23_writes : ([(424, 48), (144, 24), (168, 24), (40, 24)].all fun q => untouched wFK23.S0 0 q.1 q.2) = true :=
    by decide +kernel
theorem nx23_edge : edgeOk2 [] (nx 2 3) t0 9 wNX23.S0 [(0, 0, 688)] = true := by decide +kernel
theorem nx23_within : writesWithin wNX23.S0 [(0, 0, 688)] = true := by decide +kernel
theorem nx23_moved : ([144, 168, 40].all fun o => movedRe (nx 2 3) wNX23.S0 o (ρL 2 o)) = true := by
  decide +kernel
theorem nx23_writes : ([(424, 48)].all fun q => untouched wNX23.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
