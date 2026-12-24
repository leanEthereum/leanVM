module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 1's walks

Table `MUL` (1): from its head (`cH 1`), after `n_committed_columns` (`cN 1`), after `padding` (`cPd 1`), after
`fill` (`cFl 1`) and after the padding row's `free` (`cRf 1`); each leaf checked by `leafS4Ok 1`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk_shared wkH1 := run code jt cuts4 (cH 1).i (cH 1).S
sym_walk_shared wkN1 := run code jt cuts4 (cN 1).i (cN 1).S
sym_walk_shared wkP1 := run code jt cuts4 (cPd 1).i (cPd 1).S
sym_walk_shared wkFl1 := run code jt cuts4 (cFl 1).i (cFl 1).S
sym_walk_shared wkR1 := run code jt cuts4 (cRf 1).i (cRf 1).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH1_ok : leavesOk (run code jt cuts4 (cH 1).i (cH 1).S) (leafS4Ok 1 (cH 1)) = true := by
  decide +kernel

theorem wkN1_ok : leavesOk (run code jt cuts4 (cN 1).i (cN 1).S) (leafS4Ok 1 (cN 1)) = true := by
  decide +kernel

theorem wkP1_ok : leavesOk (run code jt cuts4 (cPd 1).i (cPd 1).S) (leafS4Ok 1 (cPd 1)) = true := by
  decide +kernel

theorem wkFl1_ok : leavesOk (run code jt cuts4 (cFl 1).i (cFl 1).S) (leafS4Ok 1 (cFl 1)) = true := by
  decide +kernel

theorem wkR1_ok : leavesOk (run code jt cuts4 (cRf 1).i (cRf 1).S) (leafS4Ok 1 (cRf 1)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
