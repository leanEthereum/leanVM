module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 4's walks

Table `JUMP` (4): from its head (`cH 4`), after `n_committed_columns` (`cN 4`), after `padding` (`cPd 4`), after
`fill` (`cFl 4`) and after the padding row's `free` (`cRf 4`); each leaf checked by `leafS4Ok 4`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk_shared wkH4 := run code jt cuts4 (cH 4).i (cH 4).S
sym_walk_shared wkN4 := run code jt cuts4 (cN 4).i (cN 4).S
sym_walk_shared wkP4 := run code jt cuts4 (cPd 4).i (cPd 4).S
sym_walk_shared wkFl4 := run code jt cuts4 (cFl 4).i (cFl 4).S
sym_walk_shared wkR4 := run code jt cuts4 (cRf 4).i (cRf 4).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH4_ok : leavesOk (run code jt cuts4 (cH 4).i (cH 4).S) (leafS4Ok 4 (cH 4)) = true := by
  decide +kernel

theorem wkN4_ok : leavesOk (run code jt cuts4 (cN 4).i (cN 4).S) (leafS4Ok 4 (cN 4)) = true := by
  decide +kernel

theorem wkP4_ok : leavesOk (run code jt cuts4 (cPd 4).i (cPd 4).S) (leafS4Ok 4 (cPd 4)) = true := by
  decide +kernel

theorem wkFl4_ok : leavesOk (run code jt cuts4 (cFl 4).i (cFl 4).S) (leafS4Ok 4 (cFl 4)) = true := by
  decide +kernel

theorem wkR4_ok : leavesOk (run code jt cuts4 (cRf 4).i (cRf 4).S) (leafS4Ok 4 (cRf 4)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
