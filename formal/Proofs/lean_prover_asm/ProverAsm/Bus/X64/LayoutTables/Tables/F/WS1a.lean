module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsS
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsS
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.W7

/-!
# `tables`' phase F: the walks of `store[1]` (fT2 to s1B4)

The entry (`fT2`'s leaf moves `store[0]`'s sum to the frame's 56 and calls `malloc(8)`), `col(v3_1, 0)` built
inline at the frame's 88, `prod(f_pc, v3_1, 0)`'s key and leaf.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wS1E := run code jt cutsS fT2.i fT2.S

sym_walk wS1M1 := run code jt cutsS s1M1.i s1M1.S

sym_walk wS1B1 := run code jt cutsS s1B1.i s1B1.S

sym_walk wS1M2 := run code jt cutsS s1M2.i s1M2.S

sym_walk wS1B2 := run code jt cutsS s1B2.i s1B2.S

sym_walk wS1D1 := run code jt cutsS s1D1.i s1D1.S

sym_walk wS1M3 := run code jt cutsS s1M3.i s1M3.S

sym_walk wS1B3 := run code jt cutsS s1B3.i s1B3.S

sym_walk wS1M4 := run code jt cutsS s1M4.i s1M4.S

/-- The frame's records in `store[1]` before its forms: phase F's, the earlier stores' sums. -/
def recsS1 : List (Nat × Nat) := recsFN ++ [(56, 24)]

/-! ## The entry and `col(v3_1, 0)` -/

theorem s1E_regs : wS1E.S0.reg .rsp = some (.ptr 0 0) ∧ wS1E.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, the last sum moved to the frame's 56. -/
theorem s1E_call : callOk2 [] [(.rax, 48)] [] fT2 s1M1 10 wS1E.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem s1E_writes : (recsFN.all fun q => untouched wS1E.S0 0 q.1 q.2) = true := by decide +kernel

theorem s1E_moved : ([280].all fun o => movedOk wS1E.S0 o (mv [(280, 56)] o)) = true := by decide +kernel

theorem s1M1_edge : edgeOk2 [] s1M1 s1B1 10 wS1M1.S1 [] = true := by decide +kernel

theorem s1M1_within : writesWithin wS1M1.S1 [] = true := by decide +kernel

theorem s1B1_regs : wS1B1.S0.reg .rsp = some (.ptr 0 0) ∧ wS1B1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem s1B1_call : callOk2 [] [(.rax, 49)] [] s1B1 s1M2 11 wS1B1.S0 [(0, 0, 2064), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem s1B1_writes : (recsFN.all fun q => untouched wS1B1.S0 0 q.1 q.2) = true := by decide +kernel

theorem s1B1_moved : ([56].all fun o => movedOk wS1B1.S0 o o) = true := by decide +kernel

theorem s1M2_edge : edgeOk2 [] s1M2 s1B2 11 wS1M2.S1 [] = true := by decide +kernel

theorem s1M2_within : writesWithin wS1M2.S1 [] = true := by decide +kernel

/-- `col(v3_1, 0)` at the frame's 88. -/
theorem s1B2_edge : edgeOk2 [] s1B2 s1D1 10 wS1B2.S0 limF1 = true := by decide +kernel

theorem s1B2_within : writesWithin wS1B2.S0 limF1 = true := by decide +kernel

theorem s1B2_inline :
    (formW 88 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 36]).all (hasWord s1B2 wS1B2.S0) = true := by
  decide +kernel

theorem s1B2_len : wroteLen wS1B2.S0 11 = true := by decide +kernel

theorem s1B2_writes : (recsS1.all fun q => untouched wS1B2.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `prod(f_pc, v3_1, 0)` -/

theorem s1D1_regs : wS1D1.S0.reg .rsp = some (.ptr 0 0) ∧ wS1D1.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem s1D1_call : callOk2 [] [(.rax, 48)] [] s1D1 s1M3 10 wS1D1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem s1D1_writes : (recsFN.all fun q => untouched wS1D1.S0 0 q.1 q.2) = true := by decide +kernel

theorem s1D1_moved : ([56, 88].all fun o => movedOk wS1D1.S0 o o) = true := by decide +kernel

theorem s1M3_edge : edgeOk2 [] s1M3 s1B3 10 wS1M3.S1 [] = true := by decide +kernel

theorem s1M3_within : writesWithin wS1M3.S1 [] = true := by decide +kernel

theorem s1B3_regs : wS1B3.S0.reg .rsp = some (.ptr 0 0) ∧ wS1B3.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem s1B3_call : callOk2 [(50, minC 36 5), (51, maxC 36 5)] [(.rax, 49)] [] s1B3 s1M4 11 wS1B3.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem s1B3_writes : (recsFN.all fun q => untouched wS1B3.S0 0 q.1 q.2) = true := by decide +kernel

theorem s1B3_moved : ([56, 88].all fun o => movedOk wS1B3.S0 o o) = true := by decide +kernel

theorem s1M4_edge : edgeOk2 [] s1M4 s1B4 11 wS1M4.S1 [] = true := by decide +kernel

theorem s1M4_within : writesWithin wS1M4.S1 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
