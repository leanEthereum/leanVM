module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WS1b

/-!
# `tables`' phase F: the walks of `store[2]` (s1A3 to s2B4)

The entry (`s1A3`'s leaf moves `store[1]`'s sum to the frame's 24 and calls `malloc(8)`), `col(v3_2, 0)` built
inline at the frame's 88, `prod(f_pc, v3_2, 0)`'s key and leaf.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wS2E := run code jt cutsS s1A3.i s1A3.S

sym_walk wS2M1 := run code jt cutsS s2M1.i s2M1.S

sym_walk wS2B1 := run code jt cutsS s2B1.i s2B1.S

sym_walk wS2M2 := run code jt cutsS s2M2.i s2M2.S

sym_walk wS2B2 := run code jt cutsS s2B2.i s2B2.S

sym_walk wS2D1 := run code jt cutsS s2D1.i s2D1.S

sym_walk wS2M3 := run code jt cutsS s2M3.i s2M3.S

sym_walk wS2B3 := run code jt cutsS s2B3.i s2B3.S

sym_walk wS2M4 := run code jt cutsS s2M4.i s2M4.S

/-- The frame's records in `store[2]` before its forms: phase F's, the earlier stores' sums. -/
def recsS2 : List (Nat × Nat) := recsFN ++ [(56, 24), (24, 24)]

/-! ## The entry and `col(v3_2, 0)` -/

theorem s2E_regs : wS2E.S0.reg .rsp = some (.ptr 0 0) ∧ wS2E.S0.reg .rdi = some (.lit 8) := by decide +kernel

/-- **`malloc(8)`**, the last sum moved to the frame's 24. -/
theorem s2E_call : callOk2 [] [(.rax, 48)] [] s1A3 s2M1 10 wS2E.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem s2E_writes : (recsFN.all fun q => untouched wS2E.S0 0 q.1 q.2) = true := by decide +kernel

theorem s2E_moved : ([56, 280].all fun o => movedOk wS2E.S0 o (mv [(280, 24)] o)) = true := by decide +kernel

theorem s2M1_edge : edgeOk2 [] s2M1 s2B1 10 wS2M1.S1 [] = true := by decide +kernel

theorem s2M1_within : writesWithin wS2M1.S1 [] = true := by decide +kernel

theorem s2B1_regs : wS2B1.S0.reg .rsp = some (.ptr 0 0) ∧ wS2B1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem s2B1_call : callOk2 [] [(.rax, 49)] [] s2B1 s2M2 11 wS2B1.S0 [(0, 0, 2064), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem s2B1_writes : (recsFN.all fun q => untouched wS2B1.S0 0 q.1 q.2) = true := by decide +kernel

theorem s2B1_moved : ([56, 24].all fun o => movedOk wS2B1.S0 o o) = true := by decide +kernel

theorem s2M2_edge : edgeOk2 [] s2M2 s2B2 11 wS2M2.S1 [] = true := by decide +kernel

theorem s2M2_within : writesWithin wS2M2.S1 [] = true := by decide +kernel

/-- `col(v3_2, 0)` at the frame's 88. -/
theorem s2B2_edge : edgeOk2 [] s2B2 s2D1 10 wS2B2.S0 limF1 = true := by decide +kernel

theorem s2B2_within : writesWithin wS2B2.S0 limF1 = true := by decide +kernel

theorem s2B2_inline :
    (formW 88 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.var 37]).all (hasWord s2B2 wS2B2.S0) = true := by
  decide +kernel

theorem s2B2_len : wroteLen wS2B2.S0 11 = true := by decide +kernel

theorem s2B2_writes : (recsS2.all fun q => untouched wS2B2.S0 0 q.1 q.2) = true := by decide +kernel

/-! ## `prod(f_pc, v3_2, 0)` -/

theorem s2D1_regs : wS2D1.S0.reg .rsp = some (.ptr 0 0) ∧ wS2D1.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem s2D1_call : callOk2 [] [(.rax, 48)] [] s2D1 s2M3 10 wS2D1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem s2D1_writes : (recsFN.all fun q => untouched wS2D1.S0 0 q.1 q.2) = true := by decide +kernel

theorem s2D1_moved : ([56, 24, 88].all fun o => movedOk wS2D1.S0 o o) = true := by decide +kernel

theorem s2M3_edge : edgeOk2 [] s2M3 s2B3 10 wS2M3.S1 [] = true := by decide +kernel

theorem s2M3_within : writesWithin wS2M3.S1 [] = true := by decide +kernel

theorem s2B3_regs : wS2B3.S0.reg .rsp = some (.ptr 0 0) ∧ wS2B3.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem s2B3_call : callOk2 [(50, minC 37 5), (51, maxC 37 5)] [(.rax, 49)] [] s2B3 s2M4 11 wS2B3.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem s2B3_writes : (recsFN.all fun q => untouched wS2B3.S0 0 q.1 q.2) = true := by decide +kernel

theorem s2B3_moved : ([56, 24, 88].all fun o => movedOk wS2B3.S0 o o) = true := by decide +kernel

theorem s2M4_edge : edgeOk2 [] s2M4 s2B4 11 wS2M4.S1 [] = true := by decide +kernel

theorem s2M4_within : writesWithin wS2M4.S1 [] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
