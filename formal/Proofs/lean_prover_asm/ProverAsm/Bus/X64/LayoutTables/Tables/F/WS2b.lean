module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WS2a

/-!
# `tables`' phase F: the walks of `store[2]` (s2B4 to s2A3)

`prod(f_pc, v3_2, 0)` a record at the frame's 408, `prod(f_fp, v3_2, 0)` built inline at 472, then the three
`add`s of `Form::sum` into the frame's 280 (accumulator at 88, element at 112).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wS2B4 := run code jt cutsS s2B4.i s2B4.S

sym_walk wS2D2 := run code jt cutsS s2D2.i s2D2.S

sym_walk wS2M5 := run code jt cutsS s2M5.i s2M5.S

sym_walk wS2B5 := run code jt cutsS s2B5.i s2B5.S

sym_walk wS2M6 := run code jt cutsS s2M6.i s2M6.S

sym_walk wS2B6 := run code jt cutsS s2B6.i s2B6.S

sym_walk wS2A1 := run code jt cutsS s2A1.i s2A1.S

sym_walk wS2A2 := run code jt cutsS s2A2.i s2A2.S

/-- `prod(f_pc, v3_2, 0)` at the frame's 408. -/
theorem s2B4_edge : edgeOk2 [] s2B4 s2D2 10 wS2B4.S0 limF = true := by decide +kernel

theorem s2B4_within : writesWithin wS2B4.S0 limF = true := by decide +kernel

theorem s2B4_inline :
    (formW 408 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord s2B4 wS2B4.S0) = true := by
  decide +kernel

theorem s2B4_len : wroteLen wS2B4.S0 11 = true := by decide +kernel

theorem s2B4_writes : ((recsS2 ++ [(88, 24)]).all fun q => untouched wS2B4.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `prod(f_fp, v3_2, 0)` -/

theorem s2D2_regs : wS2D2.S0.reg .rsp = some (.ptr 0 0) ∧ wS2D2.S0.reg .rdi = some (.lit 16) := by decide +kernel

theorem s2D2_call : callOk2 [] [(.rax, 48)] [] s2D2 s2M5 10 wS2D2.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem s2D2_writes : (recsFN.all fun q => untouched wS2D2.S0 0 q.1 q.2) = true := by decide +kernel

theorem s2D2_moved : ([56, 24, 88, 408].all fun o => movedOk wS2D2.S0 o o) = true := by decide +kernel

theorem s2M5_edge : edgeOk2 [] s2M5 s2B5 10 wS2M5.S1 [] = true := by decide +kernel

theorem s2M5_within : writesWithin wS2M5.S1 [] = true := by decide +kernel

theorem s2B5_regs : wS2B5.S0.reg .rsp = some (.ptr 0 0) ∧ wS2B5.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem s2B5_call : callOk2 [(50, minC 37 6), (51, maxC 37 6)] [(.rax, 49)] [] s2B5 s2M6 11 wS2B5.S0
    [(0, 0, 2064), (10, 0, 16)] [] [] = true := by
  decide +kernel

theorem s2B5_writes : (recsFN.all fun q => untouched wS2B5.S0 0 q.1 q.2) = true := by decide +kernel

theorem s2B5_moved : ([56, 24, 88, 408].all fun o => movedOk wS2B5.S0 o o) = true := by decide +kernel

theorem s2M6_edge : edgeOk2 [] s2M6 s2B6 11 wS2M6.S1 [] = true := by decide +kernel

theorem s2M6_within : writesWithin wS2M6.S1 [] = true := by decide +kernel

/-! ## The three `add`s -/

theorem s2B6_regs : AddRegsAt 280 88 112 wS2B6.S0 := by decide +kernel

/-- **The first `add`**: `prod(f_fp, v3_2, 0)` at the frame's 472, its root R15 the ghost 52. -/
theorem s2B6_call : callOk2 [(52, .ptr 11 0)] [] [] s2B6 s2A1 10 wS2B6.S0 [(0, 0, 2064), (11, 0, 544)]
    (addWAt 280 88 112) [] = true := by
  decide +kernel

theorem s2B6_inline :
    (formW 472 11 ++ (leafW 11 10 2).take 7 ++ keyW 10 [.var 50, .var 51]).all (hasWord s2B6 wS2B6.S0) = true := by
  decide +kernel

theorem s2B6_len : wroteLen wS2B6.S0 11 = true := by decide +kernel

/-- `Form::default()` at the frame's 88. -/
theorem s2B6_empty : ([⟨0, 88, 8, .lit 0⟩, ⟨0, 104, 8, .lit 0⟩] : List Write).all (hasWord s2B6 wS2B6.S0) = true := by
  decide +kernel

theorem s2B6_writes : (recsFN.all fun q => untouched wS2B6.S0 0 q.1 q.2) = true := by decide +kernel

/-- `col(v3_2, 0)` moved from 88 to 112, `prod(f_pc, v3_2, 0)` from 408 to 224. -/
theorem s2B6_moved : ([56, 24, 88, 408].all fun o => movedOk wS2B6.S0 o (mv [(88, 112), (408, 224)] o)) = true := by
  decide +kernel

theorem s2A1_regs : AddRegsAt 280 88 112 wS2A1.S0 := by decide +kernel

theorem s2A1_call : callOk2 [] [] [] s2A1 s2A2 10 wS2A1.S0 [(0, 0, 2064)] (addWAt 280 88 112) [] = true := by
  decide +kernel

theorem s2A1_writes : (recsFN.all fun q => untouched wS2A1.S0 0 q.1 q.2) = true := by decide +kernel

/-- The sum moved from 280 to 88, `prod(f_pc, v3_2, 0)` from 224 to 112. -/
theorem s2A1_moved :
    ([56, 24, 224, 472, 280].all fun o => movedOk wS2A1.S0 o (mv [(280, 88), (224, 112)] o)) = true := by
  decide +kernel

theorem s2A2_regs : AddRegsAt 280 88 112 wS2A2.S0 := by decide +kernel

theorem s2A2_call : callOk2 [] [] [] s2A2 s2A3 10 wS2A2.S0 [(0, 0, 2064)] (addWAt 280 88 112) [] = true := by
  decide +kernel

theorem s2A2_writes : (recsFN.all fun q => untouched wS2A2.S0 0 q.1 q.2) = true := by decide +kernel

/-- The sum moved from 280 to 88; `prod(f_fp, v3_2, 0)`'s words, which the cut knows at 472, written at 112. -/
theorem s2A2_moved :
    ([56, 24, 472, 280].all fun o => movedOk2 s2A2 wS2A2.S0 o (mv [(280, 88), (472, 112)] o)) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
