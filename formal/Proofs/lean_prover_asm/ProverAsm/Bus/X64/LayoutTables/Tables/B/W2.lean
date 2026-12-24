module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `tables`' phase B: the walks from `bC` to `bS`

`col(fp, 0)` built inline, then the call to `state_derived`: each walk's leaf and its checks.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wBC := run code jt cutsB bC.i bC.S

sym_walk wBM1 := run code jt cutsB bM1.i bM1.S

sym_walk wBB1 := run code jt cutsB bB1.i bB1.S

sym_walk wBM2 := run code jt cutsB bM2.i bM2.S

sym_walk wBB2 := run code jt cutsB bB2.i bB2.S

sym_walk wBSD := run code jt cutsB bSD.i bSD.S

/-- The frame's records once the `Flushes` is there: the columns' capacity and pointer, the `Flushes`. -/
def recsBL : List (Nat × Nat) := [(384, 8), (376, 8), (1176, 48)]

/-- The writes of a leaf that builds a one-term form inline: the frame, the key's buffer, the leaf. -/
def limB1 : List (Nat × Nat × Nat) := [(0, 0, 2064), (50, 0, 8), (51, 0, 544)]

/-! ## `col(fp, 0)`, inline -/

theorem bC_regs : wBC.S0.reg .rsp = some (.ptr 0 0) ∧ wBC.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem bC_call : callOk2 [] [(.rax, 48)] [] bC bM1 50 wBC.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem bC_writes : (recsBL.all fun q => untouched wBC.S0 0 q.1 q.2) = true := by decide +kernel

theorem bC_moved : ([1416].all fun o => movedOk wBC.S0 o o) = true := by decide +kernel

theorem bM1_edge : edgeOk2 [] bM1 bB1 50 wBM1.S1 [] = true := by decide +kernel

theorem bM1_within : writesWithin wBM1.S1 [] = true := by decide +kernel

theorem bB1_regs : wBB1.S0.reg .rsp = some (.ptr 0 0) ∧ wBB1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem bB1_call : callOk2 [] [(.rax, 49)] [] bB1 bM2 51 wBB1.S0 [(0, 0, 2064), (50, 0, 8)] [] [] = true := by
  decide +kernel

theorem bB1_writes : (recsBL.all fun q => untouched wBB1.S0 0 q.1 q.2) = true := by decide +kernel

theorem bB1_moved : ([1416].all fun o => movedOk wBB1.S0 o o) = true := by decide +kernel

theorem bM2_edge : edgeOk2 [] bM2 bB2 51 wBM2.S1 [] = true := by decide +kernel

theorem bM2_within : writesWithin wBM2.S1 [] = true := by decide +kernel

/-- `col(fp, 0)` at the frame's 408. -/
theorem bB2_edge : edgeOk2 [] bB2 bSD 50 wBB2.S0 limB1 = true := by decide +kernel

theorem bB2_within : writesWithin wBB2.S0 limB1 = true := by decide +kernel

theorem bB2_inline :
    (formW 408 51 ++ (leafW 51 50 1).take 7 ++ keyW 50 [.var 32]).all (hasWord bB2 wBB2.S0) = true := by
  decide +kernel

theorem bB2_len : wroteLen wBB2.S0 51 = true := by decide +kernel

theorem bB2_writes : ((recsBL ++ [(1416, 24)]).all fun q => untouched wBB2.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `state_derived` -/

/-- `state_derived`'s arguments: RDI the `Flushes` (the frame's 1176), RSI `pc` (R13), RDX `fp` (R14), RCX the next
`pc` (1416), R8 the next `fp` (408). -/
theorem bSD_regs : wBSD.S0.reg .rsp = some (.ptr 0 0) ∧ wBSD.S0.reg .rdi = some (.ptr 0 1176) ∧
    wBSD.S0.reg .rsi = some (.var 31) ∧ wBSD.S0.reg .rdx = some (.var 32) ∧ wBSD.S0.reg .rcx = some (.ptr 0 1416) ∧
    wBSD.S0.reg .r8 = some (.ptr 0 408) := by
  decide +kernel

theorem bSD_call : callOk2 [] [] [] bSD bS 50 wBSD.S0 [(0, 0, 2064)]
    ([(1176, 48), (1416, 24), (408, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem bSD_writes : ((recsBL ++ [(1416, 24), (408, 24)]).all fun q => untouched wBSD.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
