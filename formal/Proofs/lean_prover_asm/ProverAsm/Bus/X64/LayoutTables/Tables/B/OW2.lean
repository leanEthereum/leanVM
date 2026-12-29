module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts

/-!
# `tables`' phase B: the walks of `bytecode`'s operands, operands 2 and 3

Each walk's leaves and their checks: a `malloc`'s call (`_call`, `_cov`, `_regs`, `_writes`), a null test's edge
(`_edge`, `_within`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wOK2 := run code jt cutsBO (oK 2).i (oK 2).S

theorem oK2_edge : edgeOk2 [] (oK 2) (oKB 2) (oK 2).rs.length wOK2.S1 [] = true := by decide +kernel

theorem oK2_within : writesWithin wOK2.S1 [] = true := by decide +kernel

sym_walk wOKB2 := run code jt cutsBO (oKB 2).i (oKB 2).S

theorem oKB2_regs : wOKB2.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB2.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB2_call : callOk2 [] [(.rax, 108)] [] (oKB 2) (oL 2) (oKB 2).rs.length wOKB2.S0 [(0, 0, 2064), (57, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB2_cov : ((oKB 2).dirty ++ [(0, 0, 2064), (57, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 108)] []) (oKB 2) (oL 2) (oKB 2).rs.length) = true := by
  decide +kernel

theorem oKB2_writes : (recsBL.all fun q => untouched wOKB2.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB2_lim : limG (opBl 2 ++ [(107, 8)]) [(0, 0, 2064), (57, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL2 := run code jt cutsBO (oL 2).i (oL 2).S

theorem oL2_edge : edgeOk2 [] (oL 2) (oLB 2) (oL 2).rs.length wOL2.S1 [] = true := by decide +kernel

theorem oL2_within : writesWithin wOL2.S1 [] = true := by decide +kernel

sym_walk wOLB2 := run code jt cutsBO (oLB 2).i (oLB 2).S

theorem oLB2_regs : wOLB2.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB2.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB2_call : callOk2 [] [(.rax, 109)] [] (oLB 2) (oK 3) (oLB 2).rs.length wOLB2.S0
    [(0, 0, 2064), (52, 0, 264), (58, 0, 544)] [] [] = true := by decide +kernel

theorem oLB2_cov : ((oLB 2).dirty ++ [(0, 0, 2064), (52, 0, 264), (58, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 109)] []) (oLB 2) (oK 3) (oLB 2).rs.length) = true := by
  decide +kernel

theorem oLB2_writes : (recsBL.all fun q => untouched wOLB2.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB2_lim : limG (opBl 3) [(0, 0, 2064), (52, 0, 264), (58, 0, 544)] labsB.length = true := by decide +kernel

sym_walk wOK3 := run code jt cutsBO (oK 3).i (oK 3).S

theorem oK3_edge : edgeOk2 [] (oK 3) (oKB 3) (oK 3).rs.length wOK3.S1 [] = true := by decide +kernel

theorem oK3_within : writesWithin wOK3.S1 [] = true := by decide +kernel

sym_walk wOKB3 := run code jt cutsBO (oKB 3).i (oKB 3).S

theorem oKB3_regs : wOKB3.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB3.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB3_call : callOk2 [] [(.rax, 110)] [] (oKB 3) (oL 3) (oKB 3).rs.length wOKB3.S0 [(0, 0, 2064), (59, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB3_cov : ((oKB 3).dirty ++ [(0, 0, 2064), (59, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 110)] []) (oKB 3) (oL 3) (oKB 3).rs.length) = true := by
  decide +kernel

theorem oKB3_writes : (recsBL.all fun q => untouched wOKB3.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB3_lim : limG (opBl 3 ++ [(109, 8)]) [(0, 0, 2064), (59, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL3 := run code jt cutsBO (oL 3).i (oL 3).S

theorem oL3_edge : edgeOk2 [] (oL 3) (oLB 3) (oL 3).rs.length wOL3.S1 [] = true := by decide +kernel

theorem oL3_within : writesWithin wOL3.S1 [] = true := by decide +kernel

sym_walk wOLB3 := run code jt cutsBO (oLB 3).i (oLB 3).S

theorem oLB3_regs : wOLB3.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB3.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB3_call : callOk2 [] [(.rax, 111)] [] (oLB 3) (oK 4) (oLB 3).rs.length wOLB3.S0
    [(0, 0, 2064), (52, 0, 264), (60, 0, 544)] [] [] = true := by decide +kernel

theorem oLB3_cov : ((oLB 3).dirty ++ [(0, 0, 2064), (52, 0, 264), (60, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 111)] []) (oLB 3) (oK 4) (oLB 3).rs.length) = true := by
  decide +kernel

theorem oLB3_writes : (recsBL.all fun q => untouched wOLB3.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB3_lim : limG (opBl 4) [(0, 0, 2064), (52, 0, 264), (60, 0, 544)] labsB.length = true := by decide +kernel


end

end ProverAsm.Bus.X64.LayoutTables.Tables
