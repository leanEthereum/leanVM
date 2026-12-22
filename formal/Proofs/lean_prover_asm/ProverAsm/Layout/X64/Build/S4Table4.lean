module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 4's walks

Table `JUMP` (4): from its head (`cH 4`), after `n_committed_columns` (`cN 4`), after `padding` (`cP 4`), after
`fill` (`cFl 4`) and after the padding row's `free` (`cR 4`); each leaf checked by `leafS4Ok 4`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wkH4 := run code jt cuts4 (cH 4).i (cH 4).S
sym_walk wkN4 := run code jt cuts4 (cN 4).i (cN 4).S
sym_walk wkP4 := run code jt cuts4 (cP 4).i (cP 4).S
sym_walk wkFl4 := run code jt cuts4 (cFl 4).i (cFl 4).S
sym_walk wkR4 := run code jt cuts4 (cR 4).i (cR 4).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH4_ok : leavesOk (run code jt cuts4 (cH 4).i (cH 4).S) (leafS4Ok 4 (cH 4)) = true := by
  rw [wkH4]; decide +kernel

theorem wkN4_ok : leavesOk (run code jt cuts4 (cN 4).i (cN 4).S) (leafS4Ok 4 (cN 4)) = true := by
  rw [wkN4]; decide +kernel

theorem wkP4_ok : leavesOk (run code jt cuts4 (cP 4).i (cP 4).S) (leafS4Ok 4 (cP 4)) = true := by
  rw [wkP4]; decide +kernel

theorem wkFl4_ok : leavesOk (run code jt cuts4 (cFl 4).i (cFl 4).S) (leafS4Ok 4 (cFl 4)) = true := by
  rw [wkFl4]; decide +kernel

theorem wkR4_ok : leavesOk (run code jt cuts4 (cR 4).i (cR 4).S) (leafS4Ok 4 (cR 4)) = true := by
  rw [wkR4]; decide +kernel

end

end ProverAsm.Layout.X64.Build
