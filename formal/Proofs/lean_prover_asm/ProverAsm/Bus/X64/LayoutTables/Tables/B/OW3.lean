module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts

/-!
# `tables`' phase B: the walks of `bytecode`'s operands, operands 4 and 5

Each walk's leaves and their checks: a `malloc`'s call (`_call`, `_cov`, `_regs`, `_writes`), a null test's edge
(`_edge`, `_within`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wOK4 := run code jt cutsBO (oK 4).i (oK 4).S

theorem oK4_edge : edgeOk2 [] (oK 4) (oKB 4) (oK 4).rs.length wOK4.S1 [] = true := by decide +kernel

theorem oK4_within : writesWithin wOK4.S1 [] = true := by decide +kernel

sym_walk wOKB4 := run code jt cutsBO (oKB 4).i (oKB 4).S

theorem oKB4_regs : wOKB4.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB4.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB4_call : callOk2 [] [(.rax, 112)] [] (oKB 4) (oL 4) (oKB 4).rs.length wOKB4.S0 [(0, 0, 2064), (61, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB4_cov : ((oKB 4).dirty ++ [(0, 0, 2064), (61, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 112)] []) (oKB 4) (oL 4) (oKB 4).rs.length) = true := by
  decide +kernel

theorem oKB4_writes : (recsBL.all fun q => untouched wOKB4.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB4_lim : limG (opBl 4 ++ [(111, 8)]) [(0, 0, 2064), (61, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL4 := run code jt cutsBO (oL 4).i (oL 4).S

theorem oL4_edge : edgeOk2 [] (oL 4) (oLB 4) (oL 4).rs.length wOL4.S1 [] = true := by decide +kernel

theorem oL4_within : writesWithin wOL4.S1 [] = true := by decide +kernel

sym_walk wOLB4 := run code jt cutsBO (oLB 4).i (oLB 4).S

theorem oLB4_regs : wOLB4.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB4.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB4_call : callOk2 [] [(.rax, 113)] [] (oLB 4) (oK 5) (oLB 4).rs.length wOLB4.S0
    [(0, 0, 2064), (52, 0, 264), (62, 0, 544)] [] [] = true := by decide +kernel

theorem oLB4_cov : ((oLB 4).dirty ++ [(0, 0, 2064), (52, 0, 264), (62, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 113)] []) (oLB 4) (oK 5) (oLB 4).rs.length) = true := by
  decide +kernel

theorem oLB4_writes : (recsBL.all fun q => untouched wOLB4.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB4_lim : limG (opBl 5) [(0, 0, 2064), (52, 0, 264), (62, 0, 544)] labsB.length = true := by decide +kernel

sym_walk wOK5 := run code jt cutsBO (oK 5).i (oK 5).S

theorem oK5_edge : edgeOk2 [] (oK 5) (oKB 5) (oK 5).rs.length wOK5.S1 [] = true := by decide +kernel

theorem oK5_within : writesWithin wOK5.S1 [] = true := by decide +kernel

sym_walk wOKB5 := run code jt cutsBO (oKB 5).i (oKB 5).S

theorem oKB5_regs : wOKB5.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB5.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB5_call : callOk2 [] [(.rax, 114)] [] (oKB 5) (oL 5) (oKB 5).rs.length wOKB5.S0 [(0, 0, 2064), (63, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB5_cov : ((oKB 5).dirty ++ [(0, 0, 2064), (63, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 114)] []) (oKB 5) (oL 5) (oKB 5).rs.length) = true := by
  decide +kernel

theorem oKB5_writes : (recsBL.all fun q => untouched wOKB5.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB5_lim : limG (opBl 5 ++ [(113, 8)]) [(0, 0, 2064), (63, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL5 := run code jt cutsBO (oL 5).i (oL 5).S

theorem oL5_edge : edgeOk2 [] (oL 5) (oLB 5) (oL 5).rs.length wOL5.S1 [] = true := by decide +kernel

theorem oL5_within : writesWithin wOL5.S1 [] = true := by decide +kernel

sym_walk wOLB5 := run code jt cutsBO (oLB 5).i (oLB 5).S

theorem oLB5_regs : wOLB5.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB5.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB5_call : callOk2 [] [(.rax, 115)] [] (oLB 5) (oK 6) (oLB 5).rs.length wOLB5.S0
    [(0, 0, 2064), (52, 0, 264), (64, 0, 544)] [] [] = true := by decide +kernel

theorem oLB5_cov : ((oLB 5).dirty ++ [(0, 0, 2064), (52, 0, 264), (64, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 115)] []) (oLB 5) (oK 6) (oLB 5).rs.length) = true := by
  decide +kernel

theorem oLB5_writes : (recsBL.all fun q => untouched wOLB5.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB5_lim : limG (opBl 6) [(0, 0, 2064), (52, 0, 264), (64, 0, 544)] labsB.length = true := by decide +kernel


end

end ProverAsm.Bus.X64.LayoutTables.Tables
