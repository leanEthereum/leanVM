module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 2's walks

Table `SET` (2): from its head (`cH 2`), after `n_committed_columns` (`cN 2`), after `padding` (`cPd 2`), after
`fill` (`cFl 2`) and after the padding row's `free` (`cRf 2`); each leaf checked by `leafS4Ok 2`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk_shared wkH2 := run code jt cuts4 (cH 2).i (cH 2).S
sym_walk_shared wkN2 := run code jt cuts4 (cN 2).i (cN 2).S
sym_walk_shared wkP2 := run code jt cuts4 (cPd 2).i (cPd 2).S
sym_walk_shared wkFl2 := run code jt cuts4 (cFl 2).i (cFl 2).S
sym_walk_shared wkR2 := run code jt cuts4 (cRf 2).i (cRf 2).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH2_ok : leavesOk (run code jt cuts4 (cH 2).i (cH 2).S) (leafS4Ok 2 (cH 2)) = true := by
  decide +kernel

theorem wkN2_ok : leavesOk (run code jt cuts4 (cN 2).i (cN 2).S) (leafS4Ok 2 (cN 2)) = true := by
  decide +kernel

theorem wkP2_ok : leavesOk (run code jt cuts4 (cPd 2).i (cPd 2).S) (leafS4Ok 2 (cPd 2)) = true := by
  decide +kernel

theorem wkFl2_ok : leavesOk (run code jt cuts4 (cFl 2).i (cFl 2).S) (leafS4Ok 2 (cFl 2)) = true := by
  decide +kernel

theorem wkR2_ok : leavesOk (run code jt cuts4 (cRf 2).i (cRf 2).S) (leafS4Ok 2 (cRf 2)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
