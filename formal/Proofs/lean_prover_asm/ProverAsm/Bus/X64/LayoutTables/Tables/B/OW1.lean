module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.OCuts

/-!
# `tables`' phase B: the walks of `bytecode`'s operands, operands 0 and 1

Each walk's leaves and their checks: a `malloc`'s call (`_call`, `_cov`, `_regs`, `_writes`), a null test's edge
(`_edge`, `_within`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutTables ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

sym_walk wOK0 := run code jt cutsBO (oK 0).i (oK 0).S

theorem oK0_edge : edgeOk2 [] (oK 0) (oKB 0) (oK 0).rs.length wOK0.S1 [] = true := by decide +kernel

theorem oK0_within : writesWithin wOK0.S1 [] = true := by decide +kernel

sym_walk wOKB0 := run code jt cutsBO (oKB 0).i (oKB 0).S

theorem oKB0_regs : wOKB0.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB0.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB0_call : callOk2 [] [(.rax, 104)] [] (oKB 0) (oL 0) (oKB 0).rs.length wOKB0.S0 [(0, 0, 2064), (53, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB0_cov : ((oKB 0).dirty ++ [(0, 0, 2064), (53, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 104)] []) (oKB 0) (oL 0) (oKB 0).rs.length) = true := by
  decide +kernel

theorem oKB0_writes : (recsBL.all fun q => untouched wOKB0.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB0_lim : limG (opBl 0 ++ [(103, 8)]) [(0, 0, 2064), (53, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL0 := run code jt cutsBO (oL 0).i (oL 0).S

theorem oL0_edge : edgeOk2 [] (oL 0) (oLB 0) (oL 0).rs.length wOL0.S1 [] = true := by decide +kernel

theorem oL0_within : writesWithin wOL0.S1 [] = true := by decide +kernel

sym_walk wOLB0 := run code jt cutsBO (oLB 0).i (oLB 0).S

theorem oLB0_regs : wOLB0.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB0.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB0_call : callOk2 [] [(.rax, 105)] [] (oLB 0) (oK 1) (oLB 0).rs.length wOLB0.S0
    [(0, 0, 2064), (52, 0, 264), (54, 0, 544)] [] [] = true := by decide +kernel

theorem oLB0_cov : ((oLB 0).dirty ++ [(0, 0, 2064), (52, 0, 264), (54, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 105)] []) (oLB 0) (oK 1) (oLB 0).rs.length) = true := by
  decide +kernel

theorem oLB0_writes : (recsBL.all fun q => untouched wOLB0.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB0_lim : limG (opBl 1) [(0, 0, 2064), (52, 0, 264), (54, 0, 544)] labsB.length = true := by decide +kernel

sym_walk wOK1 := run code jt cutsBO (oK 1).i (oK 1).S

theorem oK1_edge : edgeOk2 [] (oK 1) (oKB 1) (oK 1).rs.length wOK1.S1 [] = true := by decide +kernel

theorem oK1_within : writesWithin wOK1.S1 [] = true := by decide +kernel

sym_walk wOKB1 := run code jt cutsBO (oKB 1).i (oKB 1).S

theorem oKB1_regs : wOKB1.S0.reg .rsp = some (.ptr 0 0) ∧ wOKB1.S0.reg .rdi = some (.lit 544) := by decide +kernel

theorem oKB1_call : callOk2 [] [(.rax, 106)] [] (oKB 1) (oL 1) (oKB 1).rs.length wOKB1.S0 [(0, 0, 2064), (55, 0, 8)] []
    [] = true := by decide +kernel

theorem oKB1_cov : ((oKB 1).dirty ++ [(0, 0, 2064), (55, 0, 8)] ++ []).all
    (coveredP [] (exOf [(.rax, 106)] []) (oKB 1) (oL 1) (oKB 1).rs.length) = true := by
  decide +kernel

theorem oKB1_writes : (recsBL.all fun q => untouched wOKB1.S0 0 q.1 q.2) = true := by decide +kernel

theorem oKB1_lim : limG (opBl 1 ++ [(105, 8)]) [(0, 0, 2064), (55, 0, 8)] labsB.length = true := by decide +kernel

sym_walk wOL1 := run code jt cutsBO (oL 1).i (oL 1).S

theorem oL1_edge : edgeOk2 [] (oL 1) (oLB 1) (oL 1).rs.length wOL1.S1 [] = true := by decide +kernel

theorem oL1_within : writesWithin wOL1.S1 [] = true := by decide +kernel

sym_walk wOLB1 := run code jt cutsBO (oLB 1).i (oLB 1).S

theorem oLB1_regs : wOLB1.S0.reg .rsp = some (.ptr 0 0) ∧ wOLB1.S0.reg .rdi = some (.lit 8) := by decide +kernel

theorem oLB1_call : callOk2 [] [(.rax, 107)] [] (oLB 1) (oK 2) (oLB 1).rs.length wOLB1.S0
    [(0, 0, 2064), (52, 0, 264), (56, 0, 544)] [] [] = true := by decide +kernel

theorem oLB1_cov : ((oLB 1).dirty ++ [(0, 0, 2064), (52, 0, 264), (56, 0, 544)] ++ []).all
    (coveredP [] (exOf [(.rax, 107)] []) (oLB 1) (oK 2) (oLB 1).rs.length) = true := by
  decide +kernel

theorem oLB1_writes : (recsBL.all fun q => untouched wOLB1.S0 0 q.1 q.2) = true := by decide +kernel

theorem oLB1_lim : limG (opBl 2) [(0, 0, 2064), (52, 0, 264), (56, 0, 544)] labsB.length = true := by decide +kernel


end

end ProverAsm.Bus.X64.LayoutTables.Tables
