module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 5's walks

Table `KECCAK` (5): from its head (`cH 5`), after `n_committed_columns` (`cN 5`), after `padding` (`cP 5`), after
`fill` (`cFl 5`) and after the padding row's `free` (`cR 5`); each leaf checked by `leafS4Ok 5`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wkH5 := run code jt cuts4 (cH 5).i (cH 5).S
sym_walk wkN5 := run code jt cuts4 (cN 5).i (cN 5).S
sym_walk wkP5 := run code jt cuts4 (cP 5).i (cP 5).S
sym_walk wkFl5 := run code jt cuts4 (cFl 5).i (cFl 5).S
sym_walk wkR5 := run code jt cuts4 (cR 5).i (cR 5).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH5_ok : leavesOk (run code jt cuts4 (cH 5).i (cH 5).S) (leafS4Ok 5 (cH 5)) = true := by
  rw [wkH5]; decide +kernel

theorem wkN5_ok : leavesOk (run code jt cuts4 (cN 5).i (cN 5).S) (leafS4Ok 5 (cN 5)) = true := by
  rw [wkN5]; decide +kernel

theorem wkP5_ok : leavesOk (run code jt cuts4 (cP 5).i (cP 5).S) (leafS4Ok 5 (cP 5)) = true := by
  rw [wkP5]; decide +kernel

theorem wkFl5_ok : leavesOk (run code jt cuts4 (cFl 5).i (cFl 5).S) (leafS4Ok 5 (cFl 5)) = true := by
  rw [wkFl5]; decide +kernel

theorem wkR5_ok : leavesOk (run code jt cuts4 (cR 5).i (cR 5).S) (leafS4Ok 5 (cR 5)) = true := by
  rw [wkR5]; decide +kernel

end

end ProverAsm.Layout.X64.Build
