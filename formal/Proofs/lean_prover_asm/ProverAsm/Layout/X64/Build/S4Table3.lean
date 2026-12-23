module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 3's walks

Table `DEREF` (3): from its head (`cH 3`), after `n_committed_columns` (`cN 3`), after `padding` (`cPd 3`), after
`fill` (`cFl 3`) and after the padding row's `free` (`cRf 3`); each leaf checked by `leafS4Ok 3`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk_shared wkH3 := run code jt cuts4 (cH 3).i (cH 3).S
sym_walk_shared wkN3 := run code jt cuts4 (cN 3).i (cN 3).S
sym_walk_shared wkP3 := run code jt cuts4 (cPd 3).i (cPd 3).S
sym_walk_shared wkFl3 := run code jt cuts4 (cFl 3).i (cFl 3).S
sym_walk_shared wkR3 := run code jt cuts4 (cRf 3).i (cRf 3).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH3_ok : leavesOk (run code jt cuts4 (cH 3).i (cH 3).S) (leafS4Ok 3 (cH 3)) = true := by
  decide +kernel

theorem wkN3_ok : leavesOk (run code jt cuts4 (cN 3).i (cN 3).S) (leafS4Ok 3 (cN 3)) = true := by
  decide +kernel

theorem wkP3_ok : leavesOk (run code jt cuts4 (cPd 3).i (cPd 3).S) (leafS4Ok 3 (cPd 3)) = true := by
  decide +kernel

theorem wkFl3_ok : leavesOk (run code jt cuts4 (cFl 3).i (cFl 3).S) (leafS4Ok 3 (cFl 3)) = true := by
  decide +kernel

theorem wkR3_ok : leavesOk (run code jt cuts4 (cRf 3).i (cRf 3).S) (leafS4Ok 3 (cRf 3)) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
