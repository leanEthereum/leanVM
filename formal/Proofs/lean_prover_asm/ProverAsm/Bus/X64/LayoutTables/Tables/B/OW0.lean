module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts

/-!
# `tables`' phase B: the walks of `bytecode`'s operands, from `bS` to operand 0's `malloc(8)`

Each walk's leaves and their checks: a `malloc`'s call (`_call`, `_cov`, `_regs`, `_writes`), a null test's edge
(`_edge`, `_within`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wBS := run code jt cutsBO bS.i bS.S

theorem bS_regs : wBS.S0.reg .rsp = some (.ptr 0 0) ∧ wBS.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem bS_call : callOk2 [] [(.rax, 100)] [] bS bM3 bS.rs.length wBS.S0 [(0, 0, 2064)] [] [] = true :=
    by decide +kernel

theorem bS_cov : (bS.dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 100)] []) bS bM3 bS.rs.length) = true := by
  decide +kernel

theorem bS_writes : (recsBL.all fun q => untouched wBS.S0 0 q.1 q.2) = true := by decide +kernel

theorem bS_lim : limG [] [(0, 0, 2064)] labsB.length = true := by decide +kernel

sym_walk wBM3 := run code jt cutsBO bM3.i bM3.S

theorem bM3_edge : edgeOk2 [] bM3 bB3 bM3.rs.length wBM3.S1 [] = true := by decide +kernel

theorem bM3_within : writesWithin wBM3.S1 [] = true := by decide +kernel

sym_walk wBB3 := run code jt cutsBO bB3.i bB3.S

theorem bB3_regs : wBB3.S0.reg .rsp = some (.ptr 0 0) ∧ wBB3.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem bB3_call : callOk2 [] [(.rax, 101)] [] bB3 bM4 bB3.rs.length wBB3.S0 [(0, 0, 2064), (50, 0, 8)] [] [] = true :=
    by decide +kernel

theorem bB3_cov : (bB3.dirty ++ [(0, 0, 2064), (50, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 101)] []) bB3 bM4 bB3.rs.length) = true := by
  decide +kernel

theorem bB3_writes : (recsBL.all fun q => untouched wBB3.S0 0 q.1 q.2) = true := by decide +kernel

theorem bB3_lim : limG [(100, 8)] [(0, 0, 2064), (50, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wBM4 := run code jt cutsBO bM4.i bM4.S

theorem bM4_edge : edgeOk2 [] bM4 bB4 bM4.rs.length wBM4.S1 [] = true := by decide +kernel

theorem bM4_within : writesWithin wBM4.S1 [] = true := by decide +kernel

sym_walk wBB4 := run code jt cutsBO bB4.i (withRo bB4 (labWB.filter fun w => w.r == 31)).S

theorem bB4_regs : wBB4.S0.reg .rsp = some (.ptr 0 0) ∧ wBB4.S0.reg .rdi = some (.lit 264) := by decide +kernel

theorem bB4_call : callOk2 [] [(.rax, 102)] [] bB4 bM5 bB4.rs.length wBB4.S0 [(0, 0, 2064), (51, 0, 544)] []
    [] = true := by decide +kernel

theorem bB4_cov : (bB4.dirty ++ [(0, 0, 2064), (51, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 102)] []) bB4 bM5 bB4.rs.length) = true := by
  decide +kernel

theorem bB4_writes : (recsBL.all fun q => untouched wBB4.S0 0 q.1 q.2) = true := by decide +kernel

theorem bB4_lim : limG [(100, 8), (101, 544)] [(0, 0, 2064), (51, 0, 544)] labsB.length = true := by decide +kernel

sym_walk wBM5 := run code jt cutsBO bM5.i bM5.S

theorem bM5_edge : edgeOk2 [] bM5 bB5 bM5.rs.length wBM5.S1 [] = true := by decide +kernel

theorem bM5_within : writesWithin wBM5.S1 [] = true := by decide +kernel

sym_walk wBB5 := run code jt cutsBO bB5.i bB5.S

theorem bB5_regs : wBB5.S0.reg .rsp = some (.ptr 0 0) ∧ wBB5.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem bB5_call : callOk2 [] [(.rax, 103)] [] bB5 (oK 0) bB5.rs.length wBB5.S0 [(0, 0, 2064)] [] [] = true :=
    by decide +kernel

theorem bB5_cov : (bB5.dirty ++ [(0, 0, 2064)] ++ []).all
    (coveredP [] (exOf [(.rax, 103)] []) bB5 (oK 0) bB5.rs.length) = true := by
  decide +kernel

theorem bB5_writes : (recsBL.all fun q => untouched wBB5.S0 0 q.1 q.2) = true := by decide +kernel

theorem bB5_lim : limG (opBl 0) [(0, 0, 2064)] labsB.length = true := by decide +kernel


end

end ProverAsm.Bus.X64.LayoutTables.Tables
