module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts

/-!
# `tables`' phase B: the walks of `bytecode`'s operands, operands 6 and 7

Each walk's leaves and their checks: a `malloc`'s call (`_call`, `_cov`, `_regs`, `_writes`), a null test's edge
(`_edge`, `_within`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wOK6 := run code jt cutsBO (oK 6).i (oK 6).S

theorem oK6_edge : edgeOk2 [] (oK 6) (oKB 6) (oK 6).rs.length wOK6.S1 [] = true := by decide +kernel

theorem oK6_within : writesWithin wOK6.S1 [] = true := by decide +kernel

sym_walk wOKB6 := run code jt cutsBO (oKB 6).i (oKB 6).S

theorem oKB6_regs : wOKB6.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB6.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB6_call : callOk2 [] [(.rax, 116)] [] (oKB 6) (oL 6) (oKB 6).rs.length wOKB6.S0 [(0, 0, 2064), (65, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB6_cov : ((oKB 6).dirty ++ [(0, 0, 2064), (65, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 116)] []) (oKB 6) (oL 6) (oKB 6).rs.length) = true := by
  decide +kernel

theorem oKB6_writes : (recsBL.all fun q => untouched wOKB6.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB6_lim : limG (opBl 6 ++ [(115, 8)]) [(0, 0, 2064), (65, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL6 := run code jt cutsBO (oL 6).i (oL 6).S

theorem oL6_edge : edgeOk2 [] (oL 6) (oLB 6) (oL 6).rs.length wOL6.S1 [] = true := by decide +kernel

theorem oL6_within : writesWithin wOL6.S1 [] = true := by decide +kernel

sym_walk wOLB6 := run code jt cutsBO (oLB 6).i (oLB 6).S

theorem oLB6_regs : wOLB6.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB6.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB6_call : callOk2 [] [(.rax, 117)] [] (oLB 6) (oK 7) (oLB 6).rs.length wOLB6.S0
    [(0, 0, 2064), (52, 0, 264), (66, 0, 544)] [] [] = true := by decide +kernel

theorem oLB6_cov : ((oLB 6).dirty ++ [(0, 0, 2064), (52, 0, 264), (66, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 117)] []) (oLB 6) (oK 7) (oLB 6).rs.length) = true := by
  decide +kernel

theorem oLB6_writes : (recsBL.all fun q => untouched wOLB6.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB6_lim : limG (opBl 7) [(0, 0, 2064), (52, 0, 264), (66, 0, 544)] labsB.length = true := by decide +kernel

sym_walk wOK7 := run code jt cutsBO (oK 7).i (oK 7).S

theorem oK7_edge : edgeOk2 [] (oK 7) (oKB 7) (oK 7).rs.length wOK7.S1 [] = true := by decide +kernel

theorem oK7_within : writesWithin wOK7.S1 [] = true := by decide +kernel

sym_walk wOKB7 := run code jt cutsBO (oKB 7).i (oKB 7).S

theorem oKB7_regs : wOKB7.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB7.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB7_call : callOk2 [] [(.rax, 118)] [] (oKB 7) (oL 7) (oKB 7).rs.length wOKB7.S0 [(0, 0, 2064), (67, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB7_cov : ((oKB 7).dirty ++ [(0, 0, 2064), (67, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 118)] []) (oKB 7) (oL 7) (oKB 7).rs.length) = true := by
  decide +kernel

theorem oKB7_writes : (recsBL.all fun q => untouched wOKB7.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB7_lim : limG (opBl 7 ++ [(117, 8)]) [(0, 0, 2064), (67, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL7 := run code jt cutsBO (oL 7).i (oL 7).S

theorem oL7_edge : edgeOk2 [] (oL 7) (oLB 7) (oL 7).rs.length wOL7.S1 [] = true := by decide +kernel

theorem oL7_within : writesWithin wOL7.S1 [] = true := by decide +kernel

sym_walk wOLB7 := run code jt cutsBO (oLB 7).i (oLB 7).S

theorem oLB7_regs : wOLB7.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB7.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB7_call : callOk2 [] [(.rax, 119)] [] (oLB 7) (oK 8) (oLB 7).rs.length wOLB7.S0
    [(0, 0, 2064), (52, 0, 264), (68, 0, 544)] [] [] = true := by decide +kernel

theorem oLB7_cov : ((oLB 7).dirty ++ [(0, 0, 2064), (52, 0, 264), (68, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 119)] []) (oLB 7) (oK 8) (oLB 7).rs.length) = true := by
  decide +kernel

theorem oLB7_writes : (recsBL.all fun q => untouched wOLB7.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB7_lim : limG (opBl 8) [(0, 0, 2064), (52, 0, 264), (68, 0, 544)] labsB.length = true := by decide +kernel


end

end ProverAsm.Bus.X64.LayoutTables.Tables
