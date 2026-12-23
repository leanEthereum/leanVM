module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsU
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.WT

/-!
# `tables`' phase F: the walks of `bytecode`'s operands (`fS` to `u1Bk`)
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wUS := run code jt cutsU fS.i fS.S

sym_walk wUM11 := run code jt cutsU fM11.i fM11.S

sym_walk wUB11 := run code jt cutsU fB11.i fB11.S

sym_walk wU1M := run code jt cutsU u1M.i u1M.S

sym_walk wU1B := run code jt cutsU u1B.i u1B.S

sym_walk wU1Mk := run code jt cutsU u1Mk.i u1Mk.S

sym_walk wU1Bk := run code jt cutsU u1Bk.i u1Bk.S

/-- The frame's records F keeps through the operands: its tables and columns, the `Flushes`, the stores. -/
def recsU : List (Nat × Nat) := recsFL ++ [(88, 24), (112, 24), (136, 24)]

/-- The ranges a leaf making an operand a record writes: the frame, the key's buffer, the leaf. -/
def limU : List (Nat × Nat × Nat) := [(0, 0, 2064), (11, 0, 8), (12, 0, 544)]

/-! ## The buffer -/

theorem fS_regs : wUS.S0.reg .rsp = some (.ptr 0 0) ∧ wUS.S0.reg .rdi = some (.lit 120) := by
  decide +kernel

theorem fS_call : callOk2 [] [(.rax, 52)] [] fS fM11 10 wUS.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem fS_writes : (recsFL.all fun q => untouched wUS.S0 0 q.1 q.2) = true := by decide +kernel

theorem fS_moved : (([88, 112, 136]).all fun o => movedOk wUS.S0 o o) = true := by decide +kernel

theorem fM11_edge : edgeOk2 [] fM11 fB11 10 wUM11.S1 [] = true := by decide +kernel

theorem fM11_within : writesWithin wUM11.S1 [] = true := by decide +kernel

theorem fB11_regs : wUB11.S0.reg .rsp = some (.ptr 0 0) ∧ wUB11.S0.reg .rdi = some (.lit 8) := by
  decide +kernel

theorem fB11_call : callOk2 [] [(.rax, 48)] [] fB11 u1M 11 wUB11.S0 [(0, 0, 2064)] [] [] = true := by
  decide +kernel

theorem fB11_writes : (recsFL.all fun q => untouched wUB11.S0 0 q.1 q.2) = true := by decide +kernel

theorem fB11_moved : (([88, 112, 136]).all fun o => movedOk wUB11.S0 o o) = true := by decide +kernel

/-! ## `col(2, 0)` -/

theorem u1M_edge : edgeOk2 [] u1M u1B 11 wU1M.S1 [] = true := by decide +kernel

theorem u1M_within : writesWithin wU1M.S1 [] = true := by decide +kernel

theorem u1B_regs : wU1B.S0.reg .rsp = some (.ptr 0 0) ∧ wU1B.S0.reg .rdi = some (.lit 544) := by
  decide +kernel

theorem u1B_call : callOk2 [] [(.rax, 49)] [] u1B u1Mk 12 wU1B.S0 [(0, 0, 2064), (11, 0, 8)] [] [] = true := by
  decide +kernel

theorem u1B_writes : (recsFL.all fun q => untouched wU1B.S0 0 q.1 q.2) = true := by decide +kernel

theorem u1B_moved : (([88, 112, 136]).all fun o => movedOk wU1B.S0 o o) = true := by decide +kernel

theorem u1Mk_edge : edgeOk2 [] u1Mk u1Bk 12 wU1Mk.S1 [] = true := by decide +kernel

theorem u1Mk_within : writesWithin wU1Mk.S1 [] = true := by decide +kernel

/-- `col(2, 0)` a record at the frame's 56. -/
theorem u1Bk_edge : edgeOk2 [] u1Bk u2D 11 wU1Bk.S0 limU = true := by decide +kernel

theorem u1Bk_within : writesWithin wU1Bk.S0 limU = true := by decide +kernel

theorem u1Bk_cov : (u1Bk.dirty ++ limU).all (coveredP [] [] u1Bk u2D 11) = true := by decide +kernel

theorem u1Bk_inline :
    (formW 56 12 ++ (leafW 12 11 1).take 7 ++ keyW 11 [.lit 2]).all (hasWord u1Bk wU1Bk.S0) = true := by
  decide +kernel

theorem u1Bk_len : wroteLen wU1Bk.S0 12 = true := by decide +kernel

theorem u1Bk_writes : ((recsU ++ (opsF.take 0).map fun o => (o, 24)).all fun q => untouched wU1Bk.S0 0 q.1 q.2) =
    true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Tables
