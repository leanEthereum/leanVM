module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Limb.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Move

/-!
# `limb`'s walks from the entry, cells 0 to 6

For each cell `c` and `high = h`, the walk from `entry c h` to `value_column`'s call (`value_column(from, to, at)`
with literal arguments), with its checks; for cell 8 with `high` (no lane) the edge to `cT false`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6
open ProverAsm.Bus.X64.LayoutTables.Tables (coveredP)

set_option Elab.async false

@[expose] public section

sym_walk wE0f := run code jt cuts (entry 0 false).i (entry 0 false).S

theorem e0f_regs : wE0f.S0.reg .rsp = some (.ptr 0 16) ∧ wE0f.S0.reg .rdi = some (.lit 42) ∧
    wE0f.S0.reg .rsi = some (.lit 8) ∧ wE0f.S0.reg .rdx = some (.lit 2) := by
  decide +kernel
theorem e0f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 0 false) cV 21 wE0f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e0f_cov : ((entry 0 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 0 false) cV 21) = true := by
  decide +kernel

sym_walk wE0t := run code jt cuts (entry 0 true).i (entry 0 true).S

theorem e0t_regs : wE0t.S0.reg .rsp = some (.ptr 0 16) ∧ wE0t.S0.reg .rdi = some (.lit 42) ∧
    wE0t.S0.reg .rsi = some (.lit 16) ∧ wE0t.S0.reg .rdx = some (.lit 2) := by
  decide +kernel
theorem e0t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 0 true) cV 21 wE0t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e0t_cov : ((entry 0 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 0 true) cV 21) = true := by
  decide +kernel

sym_walk wE1f := run code jt cuts (entry 1 false).i (entry 1 false).S

theorem e1f_regs : wE1f.S0.reg .rsp = some (.ptr 0 16) ∧ wE1f.S0.reg .rdi = some (.lit 42) ∧
    wE1f.S0.reg .rsi = some (.lit 24) ∧ wE1f.S0.reg .rdx = some (.lit 2) := by
  decide +kernel
theorem e1f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 1 false) cV 21 wE1f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e1f_cov : ((entry 1 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 1 false) cV 21) = true := by
  decide +kernel

sym_walk wE1t := run code jt cuts (entry 1 true).i (entry 1 true).S

theorem e1t_regs : wE1t.S0.reg .rsp = some (.ptr 0 16) ∧ wE1t.S0.reg .rdi = some (.lit 42) ∧
    wE1t.S0.reg .rsi = some (.lit 32) ∧ wE1t.S0.reg .rdx = some (.lit 2) := by
  decide +kernel
theorem e1t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 1 true) cV 21 wE1t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e1t_cov : ((entry 1 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 1 true) cV 21) = true := by
  decide +kernel

sym_walk wE2f := run code jt cuts (entry 2 false).i (entry 2 false).S

theorem e2f_regs : wE2f.S0.reg .rsp = some (.ptr 0 16) ∧ wE2f.S0.reg .rdi = some (.lit 42) ∧
    wE2f.S0.reg .rsi = some (.lit 40) ∧ wE2f.S0.reg .rdx = some (.lit 2) := by
  decide +kernel
theorem e2f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 2 false) cV 21 wE2f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e2f_cov : ((entry 2 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 2 false) cV 21) = true := by
  decide +kernel

sym_walk wE2t := run code jt cuts (entry 2 true).i (entry 2 true).S

theorem e2t_regs : wE2t.S0.reg .rsp = some (.ptr 0 16) ∧ wE2t.S0.reg .rdi = some (.lit 42) ∧
    wE2t.S0.reg .rsi = some (.lit 48) ∧ wE2t.S0.reg .rdx = some (.lit 2) := by
  decide +kernel
theorem e2t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 2 true) cV 21 wE2t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e2t_cov : ((entry 2 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 2 true) cV 21) = true := by
  decide +kernel

sym_walk wE3f := run code jt cuts (entry 3 false).i (entry 3 false).S

theorem e3f_regs : wE3f.S0.reg .rsp = some (.ptr 0 16) ∧ wE3f.S0.reg .rdi = some (.lit 48) ∧
    wE3f.S0.reg .rsi = some (.lit 56) ∧ wE3f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e3f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 3 false) cV 21 wE3f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e3f_cov : ((entry 3 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 3 false) cV 21) = true := by
  decide +kernel

sym_walk wE3t := run code jt cuts (entry 3 true).i (entry 3 true).S

theorem e3t_regs : wE3t.S0.reg .rsp = some (.ptr 0 16) ∧ wE3t.S0.reg .rdi = some (.lit 56) ∧
    wE3t.S0.reg .rsi = some (.lit 64) ∧ wE3t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e3t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 3 true) cV 21 wE3t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e3t_cov : ((entry 3 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 3 true) cV 21) = true := by
  decide +kernel

sym_walk wE4f := run code jt cuts (entry 4 false).i (entry 4 false).S

theorem e4f_regs : wE4f.S0.reg .rsp = some (.ptr 0 16) ∧ wE4f.S0.reg .rdi = some (.lit 64) ∧
    wE4f.S0.reg .rsi = some (.lit 72) ∧ wE4f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e4f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 4 false) cV 21 wE4f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e4f_cov : ((entry 4 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 4 false) cV 21) = true := by
  decide +kernel

sym_walk wE4t := run code jt cuts (entry 4 true).i (entry 4 true).S

theorem e4t_regs : wE4t.S0.reg .rsp = some (.ptr 0 16) ∧ wE4t.S0.reg .rdi = some (.lit 72) ∧
    wE4t.S0.reg .rsi = some (.lit 80) ∧ wE4t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e4t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 4 true) cV 21 wE4t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e4t_cov : ((entry 4 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 4 true) cV 21) = true := by
  decide +kernel

sym_walk wE5f := run code jt cuts (entry 5 false).i (entry 5 false).S

theorem e5f_regs : wE5f.S0.reg .rsp = some (.ptr 0 16) ∧ wE5f.S0.reg .rdi = some (.lit 80) ∧
    wE5f.S0.reg .rsi = some (.lit 82) ∧ wE5f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e5f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 5 false) cV 21 wE5f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e5f_cov : ((entry 5 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 5 false) cV 21) = true := by
  decide +kernel

sym_walk wE5t := run code jt cuts (entry 5 true).i (entry 5 true).S

theorem e5t_regs : wE5t.S0.reg .rsp = some (.ptr 0 16) ∧ wE5t.S0.reg .rdi = some (.lit 88) ∧
    wE5t.S0.reg .rsi = some (.lit 82) ∧ wE5t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e5t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 5 true) cV 21 wE5t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e5t_cov : ((entry 5 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 5 true) cV 21) = true := by
  decide +kernel

sym_walk wE6f := run code jt cuts (entry 6 false).i (entry 6 false).S

theorem e6f_regs : wE6f.S0.reg .rsp = some (.ptr 0 16) ∧ wE6f.S0.reg .rdi = some (.lit 96) ∧
    wE6f.S0.reg .rsi = some (.lit 82) ∧ wE6f.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e6f_call : callOk2 [(41, .lit 0)] [(.rax, 46), (.rdx, 47)] [] (entry 6 false) cV 21 wE6f.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e6f_cov : ((entry 6 false).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 0)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 6 false) cV 21) = true := by
  decide +kernel

sym_walk wE6t := run code jt cuts (entry 6 true).i (entry 6 true).S

theorem e6t_regs : wE6t.S0.reg .rsp = some (.ptr 0 16) ∧ wE6t.S0.reg .rdi = some (.lit 104) ∧
    wE6t.S0.reg .rsi = some (.lit 82) ∧ wE6t.S0.reg .rdx = some (.lit 0) := by
  decide +kernel
theorem e6t_call : callOk2 [(41, .lit 1)] [(.rax, 46), (.rdx, 47)] [] (entry 6 true) cV 21 wE6t.S0 [(0, 0, 640)]
    [(0, 0, 16)] [] = true := by
  decide +kernel
theorem e6t_cov : ((entry 6 true).dirty ++ [(0, 0, 640)] ++ [(0, 0, 16)]).all
    (coveredP [(41, .lit 1)] (exOf [(.rax, 46), (.rdx, 47)] []) (entry 6 true) cV 21) = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutTables.Limb
