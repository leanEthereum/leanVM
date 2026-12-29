module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Free
public import ProverAsm.Bus.X64.LayoutTables.Arith.W6
public meta import ProverAsm.Bus.X64.LayoutTables.Arith.W6
public import ProverAsm.Bus.X64.LayoutTables.Recs.Move

/-!
# `flushes_arith`'s walks: the multiply loop, lane 0

The branch on `multiply` (`wC8`: `b0` or `lh 0`), the multiply loop's helpers, and lane 0's walks: for each term,
`malloc(16)` (`lh`, `nx`), its null test (`mA`), the key and `malloc(544)` (`kA`), the null test (`mB`), the product and
`add_scaled` (`kB`), `free` of the key (`aS`), `free` of the leaf (`fK`), and the next term or lane (`nx`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFlushesArith ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables.Tables (formW leafW keyW hasWord wroteLen minV maxV)
open ProverAsm.Bus.X64.LayoutTables.Recs (movedRe freeOk)

set_option Elab.async false

@[expose] public section

/-- The ranges the leaf before `add_scaled` writes: the frame and the product's leaf. -/
def limP : List (Nat × Nat × Nat) := [(0, 0, 688), (10, 0, 544)]

/-- The product's words the leaf before `add_scaled` writes or the cut knows: its form at the frame's 64, its
leaf's first seven words, its key. -/
def prodW1 : List Write := formW 64 10 ++ (leafW 10 9 2).take 7 ++ keyW 9 [.var 55, .var 56]

/-- `Form::default()`'s root and length at the frame's 40, at a lane's first term. -/
def acc0W : List Write := [⟨0, 40, 8, .lit 0⟩, ⟨0, 56, 8, .lit 0⟩]

/-- The accumulator `add_scaled` leaves at the frame's 40: the ghosts 60 to 62. -/
def accM : List (Nat × Nat × Nat) := [(0, 40, 60), (0, 48, 61), (0, 56, 62)]

/-- Where a lane's last leaf moves the forms: the sum at 40 to 144, 168 or, after the last lane, with the others
to the frame's 40, 64 and 88. -/
def ρL (i o : Nat) : Nat :=
  if i = 2 then (if o = 40 then 88 else if o = 144 then 40 else if o = 168 then 64 else o)
  else if o = 40 then 144 + 24 * i else o

/-! ## The branch on `multiply` -/

sym_walk wC8 := run code jt cutsA c8.i c8.S

theorem c8B_edge : edgeOk2 [] c8 b0 9 wC8.S0 [] = true := by decide +kernel
theorem c8B_within : writesWithin wC8.S0 [] = true := by decide +kernel
theorem c8B_writes : ([(424, 48)].all fun q => untouched wC8.S0 0 q.1 q.2) = true := by decide +kernel
theorem c8L_edge : edgeOk2 [] c8 (lh 0) 9 wC8.S1 [(0, 0, 688)] = true := by decide +kernel
theorem c8L_within : writesWithin wC8.S1 [(0, 0, 688)] = true := by decide +kernel
theorem c8L_writes : ([(424, 48)].all fun q => untouched wC8.S1 0 q.1 q.2) = true := by decide +kernel

/-! ## Lane 0 -/
sym_walk wLH0 := run code jt cutsA (lh 0).i (lh 0).S
theorem lh0_regs : wLH0.S0.reg .rsp = some (.ptr 0 0) ∧ wLH0.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem lh0_call : callOk2 [] [(.rax, 50)] [] (lh 0) (mA 0 0) 9 wLH0.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem lh0_writes : ([(424, 48)].all fun q => untouched wLH0.S0 0 q.1 q.2) = true := by decide +kernel

/-! ### Term 0: `prod(va[0], vb[0], 0)` -/
sym_walk wMA00 := run code jt cutsA (mA 0 0).i (mA 0 0).S
sym_walk wKA00 := run code jt cutsA (kA 0 0).i (kA 0 0).S
sym_walk wMB00 := run code jt cutsA (mB 0 0).i (mB 0 0).S
sym_walk wKB00 := run code jt cutsA (kB 0 0).i (kB 0 0).S
sym_walk wAS00 := run code jt cutsA (aS 0 0).i (aS 0 0).S
sym_walk wFK00 := run code jt cutsA (fK 0 0).i (fK 0 0).S
sym_walk wNX00 := run code jt cutsA (nx 0 0).i (nx 0 0).S
theorem mA00_edge : edgeOk2 [] (mA 0 0) (kA 0 0) 9 wMA00.S1 [] = true := by decide +kernel
theorem mA00_within : writesWithin wMA00.S1 [] = true := by decide +kernel
theorem kA00_regs : wKA00.S0.reg .rsp = some (.ptr 0 0) ∧ wKA00.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA00_call : callOk2 [(55, minV 43 40), (56, maxV 43 40)] [(.rax, 51)] [] (kA 0 0) (mB 0 0) 10
    wKA00.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA00_writes : ([(424, 48)].all fun q => untouched wKA00.S0 0 q.1 q.2) = true := by decide +kernel
theorem mB00_edge : edgeOk2 [] (mB 0 0) (kB 0 0) 10 wMB00.S1 [] = true := by decide +kernel
theorem mB00_within : writesWithin wMB00.S1 [] = true := by decide +kernel
theorem kB00_regs : wKB00.S0.reg .rsp = some (.ptr 0 0) ∧ wKB00.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB00.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB00_call : callOk2 [] [] accM (kB 0 0) (aS 0 0) 11 wKB00.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB00_un : ([(424, 48)].all fun q => untouched wKB00.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB00_mv : ([].all fun o => movedRe (kB 0 0) wKB00.S0 o o) = true := by decide +kernel
theorem kB00_inline : (prodW1.all (hasWord (kB 0 0) wKB00.S0)) = true := by decide +kernel
theorem kB00_len : wroteLen wKB00.S0 10 = true := by decide +kernel
theorem kB00_acc0 : (acc0W.all (hasWord (kB 0 0) wKB00.S0)) = true := by decide +kernel
theorem aS00_regs : wAS00.S1.reg .rsp = some (.ptr 0 0) ∧ wAS00.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS00_call : callOk2 [] [] [] (aS 0 0) (fK 0 0) 10 wAS00.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS00_free : freeOk [] (aS 0 0) (fK 0 0) 10 wAS00.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS00_writes : ([(424, 48), (40, 24)].all fun q => untouched wAS00.S1 0 q.1 q.2) = true := by decide +kernel
theorem fK00_regs : wFK00.S0.reg .rsp = some (.ptr 0 0) ∧ wFK00.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK00_call : callOk2 [] [] [] (fK 0 0) (nx 0 0) 9 wFK00.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK00_free : freeOk [] (fK 0 0) (nx 0 0) 9 wFK00.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK00_writes : ([(424, 48), (40, 24)].all fun q => untouched wFK00.S0 0 q.1 q.2) = true := by decide +kernel
theorem nx00_regs : wNX00.S0.reg .rsp = some (.ptr 0 0) ∧ wNX00.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx00_call : callOk2 [] [(.rax, 50)] [] (nx 0 0) (mA 0 1) 9 wNX00.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx00_writes : ([(424, 48), (40, 24)].all fun q => untouched wNX00.S0 0 q.1 q.2) = true := by decide +kernel

/-! ### Term 1: `prod(va[1], vb[2], 0)` -/
sym_walk wMA01 := run code jt cutsA (mA 0 1).i (mA 0 1).S
sym_walk wKA01 := run code jt cutsA (kA 0 1).i (kA 0 1).S
sym_walk wMB01 := run code jt cutsA (mB 0 1).i (mB 0 1).S
sym_walk wKB01 := run code jt cutsA (kB 0 1).i (kB 0 1).S
sym_walk wAS01 := run code jt cutsA (aS 0 1).i (aS 0 1).S
sym_walk wFK01 := run code jt cutsA (fK 0 1).i (fK 0 1).S
sym_walk wNX01 := run code jt cutsA (nx 0 1).i (nx 0 1).S
theorem mA01_edge : edgeOk2 [] (mA 0 1) (kA 0 1) 9 wMA01.S1 [] = true := by decide +kernel
theorem mA01_within : writesWithin wMA01.S1 [] = true := by decide +kernel
theorem kA01_regs : wKA01.S0.reg .rsp = some (.ptr 0 0) ∧ wKA01.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA01_call : callOk2 [(55, minV 45 41), (56, maxV 45 41)] [(.rax, 51)] [] (kA 0 1) (mB 0 1) 10
    wKA01.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA01_writes : ([(424, 48), (40, 24)].all fun q => untouched wKA01.S0 0 q.1 q.2) = true := by decide +kernel
theorem mB01_edge : edgeOk2 [] (mB 0 1) (kB 0 1) 10 wMB01.S1 [] = true := by decide +kernel
theorem mB01_within : writesWithin wMB01.S1 [] = true := by decide +kernel
theorem kB01_regs : wKB01.S0.reg .rsp = some (.ptr 0 0) ∧ wKB01.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB01.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB01_call : callOk2 [] [] accM (kB 0 1) (aS 0 1) 11 wKB01.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB01_un : ([(424, 48)].all fun q => untouched wKB01.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB01_mv : ([40].all fun o => movedRe (kB 0 1) wKB01.S0 o o) = true := by decide +kernel
theorem kB01_inline : (prodW1.all (hasWord (kB 0 1) wKB01.S0)) = true := by decide +kernel
theorem kB01_len : wroteLen wKB01.S0 10 = true := by decide +kernel
theorem aS01_regs : wAS01.S1.reg .rsp = some (.ptr 0 0) ∧ wAS01.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS01_call : callOk2 [] [] [] (aS 0 1) (fK 0 1) 10 wAS01.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS01_free : freeOk [] (aS 0 1) (fK 0 1) 10 wAS01.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS01_writes : ([(424, 48), (40, 24)].all fun q => untouched wAS01.S1 0 q.1 q.2) = true := by decide +kernel
theorem fK01_regs : wFK01.S0.reg .rsp = some (.ptr 0 0) ∧ wFK01.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK01_call : callOk2 [] [] [] (fK 0 1) (nx 0 1) 9 wFK01.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK01_free : freeOk [] (fK 0 1) (nx 0 1) 9 wFK01.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK01_writes : ([(424, 48), (40, 24)].all fun q => untouched wFK01.S0 0 q.1 q.2) = true := by decide +kernel
theorem nx01_regs : wNX01.S0.reg .rsp = some (.ptr 0 0) ∧ wNX01.S0.reg .rdi = some (.lit 16) := by
  decide +kernel
theorem nx01_call : callOk2 [] [(.rax, 50)] [] (nx 0 1) (mA 0 2) 9 wNX01.S0 [(0, 0, 688)] [] [] = true := by
  decide +kernel
theorem nx01_writes : ([(424, 48), (40, 24)].all fun q => untouched wNX01.S0 0 q.1 q.2) = true := by decide +kernel

/-! ### Term 2: `prod(va[2], vb[1], 0)` -/
sym_walk wMA02 := run code jt cutsA (mA 0 2).i (mA 0 2).S
sym_walk wKA02 := run code jt cutsA (kA 0 2).i (kA 0 2).S
sym_walk wMB02 := run code jt cutsA (mB 0 2).i (mB 0 2).S
sym_walk wKB02 := run code jt cutsA (kB 0 2).i (kB 0 2).S
sym_walk wAS02 := run code jt cutsA (aS 0 2).i (aS 0 2).S
sym_walk wFK02 := run code jt cutsA (fK 0 2).i (fK 0 2).S
sym_walk wNX02 := run code jt cutsA (nx 0 2).i (nx 0 2).S
theorem mA02_edge : edgeOk2 [] (mA 0 2) (kA 0 2) 9 wMA02.S1 [] = true := by decide +kernel
theorem mA02_within : writesWithin wMA02.S1 [] = true := by decide +kernel
theorem kA02_regs : wKA02.S0.reg .rsp = some (.ptr 0 0) ∧ wKA02.S0.reg .rdi = some (.lit 544) := by
  decide +kernel
theorem kA02_call : callOk2 [(55, minV 44 42), (56, maxV 44 42)] [(.rax, 51)] [] (kA 0 2) (mB 0 2) 10
    wKA02.S0 [(0, 0, 688), (9, 0, 16)] [] [] = true := by
  decide +kernel
theorem kA02_writes : ([(424, 48), (40, 24)].all fun q => untouched wKA02.S0 0 q.1 q.2) = true := by decide +kernel
theorem mB02_edge : edgeOk2 [] (mB 0 2) (kB 0 2) 10 wMB02.S1 [] = true := by decide +kernel
theorem mB02_within : writesWithin wMB02.S1 [] = true := by decide +kernel
theorem kB02_regs : wKB02.S0.reg .rsp = some (.ptr 0 0) ∧ wKB02.S0.reg .rdi = some (.ptr 0 40) ∧
    wKB02.S0.reg .rsi = some (.ptr 0 64) := by
  decide +kernel
theorem kB02_call : callOk2 [] [] accM (kB 0 2) (aS 0 2) 11 wKB02.S0 limP [(0, 40, 64)] [] = true := by
  decide +kernel
theorem kB02_un : ([(424, 48)].all fun q => untouched wKB02.S0 0 q.1 q.2) = true := by decide +kernel
theorem kB02_mv : ([40].all fun o => movedRe (kB 0 2) wKB02.S0 o o) = true := by decide +kernel
theorem kB02_inline : (prodW1.all (hasWord (kB 0 2) wKB02.S0)) = true := by decide +kernel
theorem kB02_len : wroteLen wKB02.S0 10 = true := by decide +kernel
theorem aS02_regs : wAS02.S1.reg .rsp = some (.ptr 0 0) ∧ wAS02.S1.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem aS02_call : callOk2 [] [] [] (aS 0 2) (fK 0 2) 10 wAS02.S1 [(0, 0, 688)] [(9, 0, 16)] [] = true := by
  decide +kernel
theorem aS02_free : freeOk [] (aS 0 2) (fK 0 2) 10 wAS02.S1 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem aS02_writes : ([(424, 48), (40, 24)].all fun q => untouched wAS02.S1 0 q.1 q.2) = true := by decide +kernel
theorem fK02_regs : wFK02.S0.reg .rsp = some (.ptr 0 0) ∧ wFK02.S0.reg .rdi = some (.ptr 9 0) := by
  decide +kernel
theorem fK02_call : callOk2 [] [] [] (fK 0 2) (nx 0 2) 9 wFK02.S0 [(0, 0, 688)] [(9, 0, 544)] [] = true := by
  decide +kernel
theorem fK02_free : freeOk [] (fK 0 2) (nx 0 2) 9 wFK02.S0 [(0, 0, 688)] 9 = true := by
  decide +kernel
theorem fK02_writes : ([(424, 48), (40, 24)].all fun q => untouched wFK02.S0 0 q.1 q.2) = true := by decide +kernel
theorem nx02_edge : edgeOk2 [] (nx 0 2) (lh 1) 9 wNX02.S0 [(0, 0, 688)] = true := by decide +kernel
theorem nx02_within : writesWithin wNX02.S0 [(0, 0, 688)] = true := by decide +kernel
theorem nx02_moved : ([40].all fun o => movedRe (nx 0 2) wNX02.S0 o (ρL 0 o)) = true := by
  decide +kernel
theorem nx02_writes : ([(424, 48)].all fun q => untouched wNX02.S0 0 q.1 q.2) = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Arith
