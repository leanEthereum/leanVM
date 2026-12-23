module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 0's walks

Table `XOR` (0): from its head (`cH 0`), after `n_committed_columns` (`cN 0`), after `padding` (`cPd 0`), after
`fill` (`cFl 0`) and after the padding row's `free` (`cRf 0`); each leaf checked by `leafS4Ok 0`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk_shared wkH0 := run code jt cuts4 (cH 0).i (cH 0).S
sym_walk_shared wkN0 := run code jt cuts4 (cN 0).i (cN 0).S
sym_walk_shared wkP0 := run code jt cuts4 (cPd 0).i (cPd 0).S
sym_walk_shared wkFl0 := run code jt cuts4 (cFl 0).i (cFl 0).S
sym_walk_shared wkR0 := run code jt cuts4 (cRf 0).i (cRf 0).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH0_ok : leavesOk (run code jt cuts4 (cH 0).i (cH 0).S) (leafS4Ok 0 (cH 0)) = true := by
  decide +kernel

theorem wkN0_ok : leavesOk (run code jt cuts4 (cN 0).i (cN 0).S) (leafS4Ok 0 (cN 0)) = true := by
  decide +kernel

theorem wkP0_ok : leavesOk (run code jt cuts4 (cPd 0).i (cPd 0).S) (leafS4Ok 0 (cPd 0)) = true := by
  decide +kernel

theorem wkFl0_ok : leavesOk (run code jt cuts4 (cFl 0).i (cFl 0).S) (leafS4Ok 0 (cFl 0)) = true := by
  decide +kernel

theorem wkR0_ok : leavesOk (run code jt cuts4 (cRf 0).i (cRf 0).S) (leafS4Ok 0 (cRf 0)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
