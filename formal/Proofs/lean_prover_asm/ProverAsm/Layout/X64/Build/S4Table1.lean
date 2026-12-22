module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 1's walks

Table `MUL` (1): from its head (`cH 1`), after `n_committed_columns` (`cN 1`), after `padding` (`cP 1`), after
`fill` (`cFl 1`) and after the padding row's `free` (`cR 1`); each leaf checked by `leafS4Ok 1`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wkH1 := run code jt cuts4 (cH 1).i (cH 1).S
sym_walk wkN1 := run code jt cuts4 (cN 1).i (cN 1).S
sym_walk wkP1 := run code jt cuts4 (cP 1).i (cP 1).S
sym_walk wkFl1 := run code jt cuts4 (cFl 1).i (cFl 1).S
sym_walk wkR1 := run code jt cuts4 (cR 1).i (cR 1).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH1_ok : leavesOk (run code jt cuts4 (cH 1).i (cH 1).S) (leafS4Ok 1 (cH 1)) = true := by
  rw [wkH1]; decide +kernel

theorem wkN1_ok : leavesOk (run code jt cuts4 (cN 1).i (cN 1).S) (leafS4Ok 1 (cN 1)) = true := by
  rw [wkN1]; decide +kernel

theorem wkP1_ok : leavesOk (run code jt cuts4 (cP 1).i (cP 1).S) (leafS4Ok 1 (cP 1)) = true := by
  rw [wkP1]; decide +kernel

theorem wkFl1_ok : leavesOk (run code jt cuts4 (cFl 1).i (cFl 1).S) (leafS4Ok 1 (cFl 1)) = true := by
  rw [wkFl1]; decide +kernel

theorem wkR1_ok : leavesOk (run code jt cuts4 (cR 1).i (cR 1).S) (leafS4Ok 1 (cR 1)) = true := by
  rw [wkR1]; decide +kernel

end

end ProverAsm.Layout.X64.Build
