module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WS1a

/-!
# `tables`' phase F: the walks of `store[1]` (s1B4 to s1A3)

`prod(f_pc, v3_1, 0)` a record at the frame's 408, `prod(f_fp, v3_1, 0)` built inline at 472, then the three
`add`s of `Form::sum` into the frame's 280 (accumulator at 88, element at 112).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wS1B4 := run code jt cutsS s1B4.i s1B4.S

sym_walk wS1D2 := run code jt cutsS s1D2.i s1D2.S

sym_walk wS1M5 := run code jt cutsS s1M5.i s1M5.S

sym_walk wS1B5 := run code jt cutsS s1B5.i s1B5.S

sym_walk wS1M6 := run code jt cutsS s1M6.i s1M6.S

sym_walk wS1B6 := run code jt cutsS s1B6.i s1B6.S

sym_walk wS1A1 := run code jt cutsS s1A1.i s1A1.S

sym_walk wS1A2 := run code jt cutsS s1A2.i s1A2.S

/-- `prod(f_pc, v3_1, 0)` at the frame's 408. -/
theorem s1B4_edge : edgeOk2 [] s1B4 s1D2 10 wS1B4.S0 limF = true := by decide +kernel

theorem s1B4_within : writesWithin wS1B4.S0 limF = true := by decide +kernel

theorem s1B4_inline :
    (formW 408 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord s1B4 wS1B4.S0) = true := by
  decide +kernel

theorem s1B4_len : wroteLen wS1B4.S0 11 = true := by decide +kernel

theorem s1B4_writes : ((recsS1 ++ [(88, 24)]).all fun q => untouched wS1B4.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `prod(f_fp, v3_1, 0)` -/

theorem s1D2_regs : wS1D2.S0.reg .rsp = some (.ptr 0 0) ∧ wS1D2.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem s1D2_call : callOk2 [] [(.rax, 48)] [] s1D2 s1M5 10 wS1D2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem s1D2_writes : (recsFN.all fun q => untouched wS1D2.S0 0 q.1 q.2) = true := by decide +kernel

theorem s1D2_moved : ([56, 88, 408].all fun o => movedOk wS1D2.S0 o o) = true := by decide +kernel

theorem s1M5_edge : edgeOk2 [] s1M5 s1B5 10 wS1M5.S1 [] = true := by decide +kernel

theorem s1M5_within : writesWithin wS1M5.S1 [] = true := by decide +kernel

theorem s1B5_regs : wS1B5.S0.reg .rsp = some (.ptr 0 0) ∧ wS1B5.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem s1B5_call : callOk2 [(50, minC 36 6), (51, maxC 36 6)] [(.rax, 49)] [] s1B5 s1M6 11 wS1B5.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem s1B5_writes : (recsFN.all fun q => untouched wS1B5.S0 0 q.1 q.2) = true := by decide +kernel

theorem s1B5_moved : ([56, 88, 408].all fun o => movedOk wS1B5.S0 o o) = true := by decide +kernel

theorem s1M6_edge : edgeOk2 [] s1M6 s1B6 11 wS1M6.S1 [] = true := by decide +kernel

theorem s1M6_within : writesWithin wS1M6.S1 [] = true := by decide +kernel

/-! ## The three `add`s -/

theorem s1B6_regs : AddRegsAt 280 88 112 wS1B6.S0 := by decide +kernel

/-- **The first `add`**: `prod(f_fp, v3_1, 0)` at the frame's 472, its root R15 the ghost 52. -/
theorem s1B6_call : callOk2 [(52, .ptr 11 0)] [] [] s1B6 s1A1 10 wS1B6.S0 [(0, 0, 2064), (11, 0, 544)]
    (addWAt 280 88 112) [] = true := by
  decide +kernel

theorem s1B6_inline :
    (formW 472 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord s1B6 wS1B6.S0) = true := by
  decide +kernel

theorem s1B6_len : wroteLen wS1B6.S0 11 = true := by decide +kernel

/-- `Form::default()` at the frame's 88. -/
theorem s1B6_empty : ([⟨0, 88, 8, .lit 0⟩, ⟨0, 104, 8, .lit 0⟩] : List Write).all (hasWord s1B6 wS1B6.S0) = true := by
  decide +kernel

theorem s1B6_writes : (recsFN.all fun q => untouched wS1B6.S0 0 q.1 q.2) = true := by decide +kernel

/-- `col(v3_1, 0)` moved from 88 to 112, `prod(f_pc, v3_1, 0)` from 408 to 224. -/
theorem s1B6_moved : ([56, 88, 408].all fun o => movedOk wS1B6.S0 o (mv [(88, 112), (408, 224)] o)) = true := by
  decide +kernel

theorem s1A1_regs : AddRegsAt 280 88 112 wS1A1.S0 := by decide +kernel

theorem s1A1_call : callOk2 [] [] [] s1A1 s1A2 10 wS1A1.S0 [(0, 0, 2064)] (addWAt 280 88 112) [] = true := by
  decide +kernel

theorem s1A1_writes : (recsFN.all fun q => untouched wS1A1.S0 0 q.1 q.2) = true := by decide +kernel

/-- The sum moved from 280 to 88, `prod(f_pc, v3_1, 0)` from 224 to 112. -/
theorem s1A1_moved : ([56, 224, 472, 280].all fun o => movedOk wS1A1.S0 o (mv [(280, 88), (224, 112)] o)) = true := by
  decide +kernel

theorem s1A2_regs : AddRegsAt 280 88 112 wS1A2.S0 := by decide +kernel

theorem s1A2_call : callOk2 [] [] [] s1A2 s1A3 10 wS1A2.S0 [(0, 0, 2064)] (addWAt 280 88 112) [] = true := by
  decide +kernel

theorem s1A2_writes : (recsFN.all fun q => untouched wS1A2.S0 0 q.1 q.2) = true := by decide +kernel

/-- The sum moved from 280 to 88; `prod(f_fp, v3_1, 0)`'s words, which the cut knows at 472, written at 112. -/
theorem s1A2_moved :
    ([56, 472, 280].all fun o => movedOk2 s1A2 wS1A2.S0 o (mv [(280, 88), (472, 112)] o)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
