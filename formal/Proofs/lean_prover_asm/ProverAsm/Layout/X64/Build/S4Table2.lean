module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 2's walks

Table `SET` (2): from its head (`cH 2`), after `n_committed_columns` (`cN 2`), after `padding` (`cP 2`), after
`fill` (`cFl 2`) and after the padding row's `free` (`cR 2`); each leaf checked by `leafS4Ok 2`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wkH2 := run code jt cuts4 (cH 2).i (cH 2).S
sym_walk wkN2 := run code jt cuts4 (cN 2).i (cN 2).S
sym_walk wkP2 := run code jt cuts4 (cP 2).i (cP 2).S
sym_walk wkFl2 := run code jt cuts4 (cFl 2).i (cFl 2).S
sym_walk wkR2 := run code jt cuts4 (cR 2).i (cR 2).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH2_ok : leavesOk (run code jt cuts4 (cH 2).i (cH 2).S) (leafS4Ok 2 (cH 2)) = true := by
  rw [wkH2]; decide +kernel

theorem wkN2_ok : leavesOk (run code jt cuts4 (cN 2).i (cN 2).S) (leafS4Ok 2 (cN 2)) = true := by
  rw [wkN2]; decide +kernel

theorem wkP2_ok : leavesOk (run code jt cuts4 (cP 2).i (cP 2).S) (leafS4Ok 2 (cP 2)) = true := by
  rw [wkP2]; decide +kernel

theorem wkFl2_ok : leavesOk (run code jt cuts4 (cFl 2).i (cFl 2).S) (leafS4Ok 2 (cFl 2)) = true := by
  rw [wkFl2]; decide +kernel

theorem wkR2_ok : leavesOk (run code jt cuts4 (cR 2).i (cR 2).S) (leafS4Ok 2 (cR 2)) = true := by
  rw [wkR2]; decide +kernel

end

end ProverAsm.Layout.X64.Build
