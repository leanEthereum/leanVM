module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Limb.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `limb`'s walks from the entry, cells 7 to 12

For each cell `c` and `high = h`, the walk from `entry c h` to `value_column`'s call (`value_column(from, to, at)`
with literal arguments), with its checks; for cell 8 with `high` (no lane) the edge to `cT false`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6
open ProverAsm.Bus.X64.LayoutTables.Tables (coveredP)

set_option Elab.async false

@[expose] public section

sym_walk wE7f := run code jt cuts (entry 7 false).i (entry 7 false).S

theorem e7f_regs : wE7f.S0.reg .rsp = some (.ptr 0 16) ∧ wE7f.S0.reg .rdi = some (.lit 112) ∧
    wE7f.S0.reg .rsi = some (.lit 82) ∧ wE7f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e7f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 7 false) cV 21 wE7f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e7f_cov : ((entry 7 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 7 false) cV 21) = true := by
  decide +kernel

sym_walk wE7t := run code jt cuts (entry 7 true).i (entry 7 true).S

theorem e7t_regs : wE7t.S0.reg .rsp = some (.ptr 0 16) ∧ wE7t.S0.reg .rdi = some (.lit 120) ∧
    wE7t.S0.reg .rsi = some (.lit 82) ∧ wE7t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e7t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 7 true) cV 21 wE7t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e7t_cov : ((entry 7 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 7 true) cV 21) = true := by
  decide +kernel

sym_walk wE8f := run code jt cuts (entry 8 false).i (entry 8 false).S

theorem e8f_regs : wE8f.S0.reg .rsp = some (.ptr 0 16) ∧ wE8f.S0.reg .rdi = some (.lit 128) ∧
    wE8f.S0.reg .rsi = some (.lit 82) ∧ wE8f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e8f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 8 false) cV 21 wE8f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e8f_cov : ((entry 8 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 8 false) cV 21) = true := by
  decide +kernel

sym_walk wE8t := run code jt cuts (entry 8 true).i (entry 8 true).S

theorem e8t_edge : edgeOk2 [(41, .lit 1)] (entry 8 true) (cT false) 21 wE8t.S0 [(0, 0, 640)] = true := by
  decide +kernel
theorem e8t_cov : ((entry 8 true).dirty ++ [(0, 0, 640)]).all
    (coveredP [(41, .lit 1)] [] (entry 8 true) (cT false) 21) = true := by
  decide +kernel

sym_walk wE9f := run code jt cuts (entry 9 false).i (entry 9 false).S

theorem e9f_regs : wE9f.S0.reg .rsp = some (.ptr 0 16) ∧ wE9f.S0.reg .rdi = some (.lit 136) ∧
    wE9f.S0.reg .rsi = some (.lit 82) ∧ wE9f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e9f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 9 false) cV 21 wE9f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e9f_cov : ((entry 9 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 9 false) cV 21) = true := by
  decide +kernel

sym_walk wE9t := run code jt cuts (entry 9 true).i (entry 9 true).S

theorem e9t_regs : wE9t.S0.reg .rsp = some (.ptr 0 16) ∧ wE9t.S0.reg .rdi = some (.lit 144) ∧
    wE9t.S0.reg .rsi = some (.lit 82) ∧ wE9t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e9t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 9 true) cV 21 wE9t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e9t_cov : ((entry 9 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 9 true) cV 21) = true := by
  decide +kernel

sym_walk wE10f := run code jt cuts (entry 10 false).i (entry 10 false).S

theorem e10f_regs : wE10f.S0.reg .rsp = some (.ptr 0 16) ∧ wE10f.S0.reg .rdi = some (.lit 152) ∧
    wE10f.S0.reg .rsi = some (.lit 82) ∧ wE10f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e10f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 10 false) cV 21 wE10f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e10f_cov : ((entry 10 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 10 false) cV 21) = true := by
  decide +kernel

sym_walk wE10t := run code jt cuts (entry 10 true).i (entry 10 true).S

theorem e10t_regs : wE10t.S0.reg .rsp = some (.ptr 0 16) ∧ wE10t.S0.reg .rdi = some (.lit 160) ∧
    wE10t.S0.reg .rsi = some (.lit 82) ∧ wE10t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e10t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 10 true) cV 21 wE10t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e10t_cov : ((entry 10 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 10 true) cV 21) = true := by
  decide +kernel

sym_walk wE11f := run code jt cuts (entry 11 false).i (entry 11 false).S

theorem e11f_regs : wE11f.S0.reg .rsp = some (.ptr 0 16) ∧ wE11f.S0.reg .rdi = some (.lit 168) ∧
    wE11f.S0.reg .rsi = some (.lit 82) ∧ wE11f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e11f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 11 false) cV 21 wE11f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e11f_cov : ((entry 11 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 11 false) cV 21) = true := by
  decide +kernel

sym_walk wE11t := run code jt cuts (entry 11 true).i (entry 11 true).S

theorem e11t_regs : wE11t.S0.reg .rsp = some (.ptr 0 16) ∧ wE11t.S0.reg .rdi = some (.lit 176) ∧
    wE11t.S0.reg .rsi = some (.lit 82) ∧ wE11t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e11t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 11 true) cV 21 wE11t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e11t_cov : ((entry 11 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 11 true) cV 21) = true := by
  decide +kernel

sym_walk wE12f := run code jt cuts (entry 12 false).i (entry 12 false).S

theorem e12f_regs : wE12f.S0.reg .rsp = some (.ptr 0 16) ∧ wE12f.S0.reg .rdi = some (.lit 184) ∧
    wE12f.S0.reg .rsi = some (.lit 82) ∧ wE12f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e12f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 12 false) cV 21 wE12f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e12f_cov : ((entry 12 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 12 false) cV 21) = true := by
  decide +kernel

sym_walk wE12t := run code jt cuts (entry 12 true).i (entry 12 true).S

theorem e12t_regs : wE12t.S0.reg .rsp = some (.ptr 0 16) ∧ wE12t.S0.reg .rdi = some (.lit 192) ∧
    wE12t.S0.reg .rsi = some (.lit 82) ∧ wE12t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e12t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 12 true) cV 21 wE12t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e12t_cov : ((entry 12 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 12 true) cV 21) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Limb
