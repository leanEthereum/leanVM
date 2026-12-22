module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 0's walks

Table `XOR` (0): from its head (`cH 0`), after `n_committed_columns` (`cN 0`), after `padding` (`cP 0`), after
`fill` (`cFl 0`) and after the padding row's `free` (`cR 0`); each leaf checked by `leafS4Ok 0`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wkH0 := run code jt cuts4 (cH 0).i (cH 0).S
sym_walk wkN0 := run code jt cuts4 (cN 0).i (cN 0).S
sym_walk wkP0 := run code jt cuts4 (cP 0).i (cP 0).S
sym_walk wkFl0 := run code jt cuts4 (cFl 0).i (cFl 0).S
sym_walk wkR0 := run code jt cuts4 (cR 0).i (cR 0).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH0_ok : leavesOk (run code jt cuts4 (cH 0).i (cH 0).S) (leafS4Ok 0 (cH 0)) = true := by
  rw [wkH0]; decide +kernel

theorem wkN0_ok : leavesOk (run code jt cuts4 (cN 0).i (cN 0).S) (leafS4Ok 0 (cN 0)) = true := by
  rw [wkN0]; decide +kernel

theorem wkP0_ok : leavesOk (run code jt cuts4 (cP 0).i (cP 0).S) (leafS4Ok 0 (cP 0)) = true := by
  rw [wkP0]; decide +kernel

theorem wkFl0_ok : leavesOk (run code jt cuts4 (cFl 0).i (cFl 0).S) (leafS4Ok 0 (cFl 0)) = true := by
  rw [wkFl0]; decide +kernel

theorem wkR0_ok : leavesOk (run code jt cuts4 (cR 0).i (cR 0).S) (leafS4Ok 0 (cR 0)) = true := by
  rw [wkR0]; decide +kernel

end

end ProverAsm.Layout.X64.Build
