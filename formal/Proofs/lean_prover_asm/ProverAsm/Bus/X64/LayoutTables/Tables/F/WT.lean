module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsT
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsT
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WS2b
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Inline

/-!
# `tables`' phase F: the walks from `s2A3` to `fS`

`s2A3`'s leaf moves the stores and writes `Flushes::default()`, then `col(pc, 1)`; `col(fp, 0)` built inline; the
call to `state_derived`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wTA := run code jt cutsT s2A3.i s2A3.S

sym_walk wTC1 := run code jt cutsT fC1.i fC1.S

sym_walk wTM9 := run code jt cutsT fM9.i fM9.S

sym_walk wTB9 := run code jt cutsT fB9.i fB9.S

sym_walk wTM10 := run code jt cutsT fM10.i fM10.S

sym_walk wTB10 := run code jt cutsT fB10.i fB10.S

sym_walk wTSD := run code jt cutsT fSD.i fSD.S

/-- The frame's records once the `Flushes` is one: phase F's, the `Flushes` at 408. -/
def recsFL : List (Nat × Nat) := recsFN ++ [(408, 48)]

/-- The stores' and `col(pc, 1)`'s forms' offsets. -/
def storeO : List Nat := [88, 112, 136, 280]

/-! ## `col(pc, 1)` -/

/-- `col`'s arguments: RDI the frame's 280, RSI `pc` (`0`), RDX `1`. -/
theorem fA3_regs : wTA.S0.reg .rsp = some (.ptr 0 0) ∧ wTA.S0.reg .rdi = some (.ptr 0 280) ∧
    wTA.S0.reg .rsi = some (.lit 0) ∧ wTA.S0.reg .rdx = some (.lit 1) := by
  decide +kernel

/-- **`col(pc, 1)`**, from `s2A3` to `fC1`. -/
theorem fA3_call : callOk2 [] [] [] s2A3 fC1 10 wTA.S0 [(0, 0, 2064)] [(0, 280, 304)] [] = true := by decide +kernel

theorem fA3_writes : (recsFN.all fun q => untouched wTA.S0 0 q.1 q.2) = true := by decide +kernel

/-- The stores moved: `store[2]` from 280 to 136, `store[0]` from 56 to 88, `store[1]` from 24 to 112. -/
theorem fA3_moved : ([56, 24, 280].all fun o => movedOk wTA.S0 o (mv [(280, 136), (56, 88), (24, 112)] o)) = true := by
  decide +kernel

/-- `Flushes::default()` at the frame's 408. -/
theorem fA3_fl : wroteAll wTA.S0 (flWAt 408) = true := by decide +kernel

/-! ## `col(fp, 0)`, inline -/

theorem fC1_regs : wTC1.S0.reg .rsp = some (.ptr 0 0) ∧ wTC1.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem fC1_call : callOk2 [] [(.rax, 48)] [] fC1 fM9 10 wTC1.S0 [(0, 0, 2064)] [] [] = true := by decide +kernel

theorem fC1_writes : (recsFL.all fun q => untouched wTC1.S0 0 q.1 q.2) = true := by decide +kernel

theorem fC1_moved : (storeO.all fun o => movedOk wTC1.S0 o o) = true := by decide +kernel

theorem fM9_edge : edgeOk2 [] fM9 fB9 10 wTM9.S1 [] = true := by decide +kernel

theorem fM9_within : writesWithin wTM9.S1 [] = true := by decide +kernel

theorem fB9_regs : wTB9.S0.reg .rsp = some (.ptr 0 0) ∧ wTB9.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem fB9_call : callOk2 [] [(.rax, 49)] [] fB9 fM10 11 wTB9.S0 [(0, 0, 2064), (10, 0, 8)] [] [] = true := by
  decide +kernel

theorem fB9_writes : (recsFL.all fun q => untouched wTB9.S0 0 q.1 q.2) = true := by decide +kernel

theorem fB9_moved : (storeO.all fun o => movedOk wTB9.S0 o o) = true := by decide +kernel

theorem fM10_edge : edgeOk2 [] fM10 fB10 11 wTM10.S1 [] = true := by decide +kernel

theorem fM10_within : writesWithin wTM10.S1 [] = true := by decide +kernel

/-- `col(fp, 0)` at the frame's 200. -/
theorem fB10_edge : edgeOk2 [] fB10 fSD 10 wTB10.S0 limF1 = true := by decide +kernel

theorem fB10_within : writesWithin wTB10.S0 limF1 = true := by decide +kernel

theorem fB10_inline :
    (formW 200 11 ++ (leafW 11 10 1).take 7 ++ keyW 10 [.lit 1]).all (hasWord fB10 wTB10.S0) = true := by
  decide +kernel

theorem fB10_len : wroteLen wTB10.S0 11 = true := by decide +kernel

theorem fB10_writes : ((recsFL ++ [(88, 24), (112, 24), (136, 24), (280, 24)]).all fun q =>
    untouched wTB10.S0 0 q.1 q.2) = true := by
  decide +kernel

/-! ## `state_derived` -/

/-- `state_derived`'s arguments: RDI the `Flushes` (the frame's 408), RSI `pc` (`0`), RDX `fp` (`1`), RCX the next
`pc` (280), R8 the next `fp` (200). -/
theorem fSD_regs : wTSD.S0.reg .rsp = some (.ptr 0 0) ∧ wTSD.S0.reg .rdi = some (.ptr 0 408) ∧
    wTSD.S0.reg .rsi = some (.lit 0) ∧ wTSD.S0.reg .rdx = some (.lit 1) ∧ wTSD.S0.reg .rcx = some (.ptr 0 280) ∧
    wTSD.S0.reg .r8 = some (.ptr 0 200) := by
  decide +kernel

theorem fSD_call : callOk2 [] [] [] fSD fS 10 wTSD.S0 [(0, 0, 2064)]
    ([(408, 48), (280, 24), (200, 24)].map fun w : Nat × Nat => (0, w.1, w.1 + w.2)) [] = true := by
  decide +kernel

theorem fSD_writes : ((recsFL ++ [(88, 24), (112, 24), (136, 24), (280, 24), (200, 24)]).all fun q =>
    untouched wTSD.S0 0 q.1 q.2) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
