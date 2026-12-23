module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WUa

/-!
# `tables`' phase F: the walks of `bytecode`'s operands (`u2D` to `u3Bk`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wU2D := run code jt cutsU u2D.i u2D.S

sym_walk wU2M := run code jt cutsU u2M.i u2M.S

sym_walk wU2B := run code jt cutsU u2B.i u2B.S

sym_walk wU2Mk := run code jt cutsU u2Mk.i u2Mk.S

sym_walk wU2Bk := run code jt cutsU u2Bk.i u2Bk.S

sym_walk wU3D := run code jt cutsU u3D.i u3D.S

sym_walk wU3M := run code jt cutsU u3M.i u3M.S

sym_walk wU3B := run code jt cutsU u3B.i u3B.S

sym_walk wU3Mk := run code jt cutsU u3Mk.i u3Mk.S

sym_walk wU3Bk := run code jt cutsU u3Bk.i u3Bk.S

/-! ## `col(3, 0)` -/

theorem u2D_regs : wU2D.S0.reg .rsp = some (.ptr 0 0) ∧ wU2D.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem u2D_call : callOk2 [] [(.rax, 48)] [] u2D u2M 11 wU2D.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem u2D_writes : (recsFL.all fun q => untouched wU2D.S0 0 q.1 q.2) = true := by decide +kernel

theorem u2D_moved : (([88, 112, 136] ++ opsF.take 1).all fun o => movedOk wU2D.S0 o o) = true := by decide +kernel

theorem u2M_edge : edgeOk2 [] u2M u2B 11 wU2M.S1 [] = true := by decide +kernel

theorem u2M_within : writesWithin wU2M.S1 [] = true := by decide +kernel

theorem u2B_regs : wU2B.S0.reg .rsp = some (.ptr 0 0) ∧ wU2B.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem u2B_call : callOk2 [] [(.rax, 49)] [] u2B u2Mk 12 wU2B.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem u2B_writes : (recsFL.all fun q => untouched wU2B.S0 0 q.1 q.2) = true := by decide +kernel

theorem u2B_moved : (([88, 112, 136] ++ opsF.take 1).all fun o => movedOk wU2B.S0 o o) = true := by decide +kernel

theorem u2Mk_edge : edgeOk2 [] u2Mk u2Bk 12 wU2Mk.S1 [] = true := by decide +kernel

theorem u2Mk_within : writesWithin wU2Mk.S1 [] = true := by decide +kernel

/-- `col(3, 0)` a record at the frame's 24. -/
theorem u2Bk_edge : edgeOk2 [] u2Bk u3D 11 wU2Bk.S0 limU = true := by decide +kernel

theorem u2Bk_within : writesWithin wU2Bk.S0 limU = true := by decide +kernel

theorem u2Bk_cov : (u2Bk.dirty ++ limU).all (coveredP [] [] u2Bk u3D 11) = true := by decide +kernel

theorem u2Bk_inline :
    (formW 24 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.lit 3]).all (hasWord u2Bk wU2Bk.S0) = true := by
  decide +kernel

theorem u2Bk_len : wroteLen wU2Bk.S0 12 = true := by decide +kernel

theorem u2Bk_writes : ((recsU ++ (opsF.take 1).map fun o => (o, 24)).all fun q => untouched wU2Bk.S0 0 q.1 q.2) =
    true := by
  decide +kernel

/-! ## `col(4, 0)` -/

theorem u3D_regs : wU3D.S0.reg .rsp = some (.ptr 0 0) ∧ wU3D.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem u3D_call : callOk2 [] [(.rax, 48)] [] u3D u3M 11 wU3D.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem u3D_writes : (recsFL.all fun q => untouched wU3D.S0 0 q.1 q.2) = true := by decide +kernel

theorem u3D_moved : (([88, 112, 136] ++ opsF.take 2).all fun o => movedOk wU3D.S0 o o) = true := by decide +kernel

theorem u3M_edge : edgeOk2 [] u3M u3B 11 wU3M.S1 [] = true := by decide +kernel

theorem u3M_within : writesWithin wU3M.S1 [] = true := by decide +kernel

theorem u3B_regs : wU3B.S0.reg .rsp = some (.ptr 0 0) ∧ wU3B.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem u3B_call : callOk2 [] [(.rax, 49)] [] u3B u3Mk 12 wU3B.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem u3B_writes : (recsFL.all fun q => untouched wU3B.S0 0 q.1 q.2) = true := by decide +kernel

theorem u3B_moved : (([88, 112, 136] ++ opsF.take 2).all fun o => movedOk wU3B.S0 o o) = true := by decide +kernel

theorem u3Mk_edge : edgeOk2 [] u3Mk u3Bk 12 wU3Mk.S1 [] = true := by decide +kernel

theorem u3Mk_within : writesWithin wU3Mk.S1 [] = true := by decide +kernel

/-- `col(4, 0)` a record at the frame's 280. -/
theorem u3Bk_edge : edgeOk2 [] u3Bk u4D 11 wU3Bk.S0 limU = true := by decide +kernel

theorem u3Bk_within : writesWithin wU3Bk.S0 limU = true := by decide +kernel

theorem u3Bk_cov : (u3Bk.dirty ++ limU).all (coveredP [] [] u3Bk u4D 11) = true := by decide +kernel

theorem u3Bk_inline :
    (formW 280 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.lit 4]).all (hasWord u3Bk wU3Bk.S0) = true := by
  decide +kernel

theorem u3Bk_len : wroteLen wU3Bk.S0 12 = true := by decide +kernel

theorem u3Bk_writes : ((recsU ++ (opsF.take 2).map fun o => (o, 24)).all fun q => untouched wU3Bk.S0 0 q.1 q.2) =
    true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
