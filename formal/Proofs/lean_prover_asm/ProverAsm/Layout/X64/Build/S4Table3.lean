module

public import ProverAsm.Layout.X64.Build.S4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The tables' loop (S4): table 3's walks

Table `DEREF` (3): from its head (`cH 3`), after `n_committed_columns` (`cN 3`), after `padding` (`cP 3`), after
`fill` (`cFl 3`) and after the padding row's `free` (`cR 3`); each leaf checked by `leafS4Ok 3`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wkH3 := run code jt cuts4 (cH 3).i (cH 3).S
sym_walk wkN3 := run code jt cuts4 (cN 3).i (cN 3).S
sym_walk wkP3 := run code jt cuts4 (cP 3).i (cP 3).S
sym_walk wkFl3 := run code jt cuts4 (cFl 3).i (cFl 3).S
sym_walk wkR3 := run code jt cuts4 (cR 3).i (cR 3).S

/-! ## The edge checks, each in the module of its walk -/

theorem wkH3_ok : leavesOk (run code jt cuts4 (cH 3).i (cH 3).S) (leafS4Ok 3 (cH 3)) = true := by
  rw [wkH3]; decide +kernel

theorem wkN3_ok : leavesOk (run code jt cuts4 (cN 3).i (cN 3).S) (leafS4Ok 3 (cN 3)) = true := by
  rw [wkN3]; decide +kernel

theorem wkP3_ok : leavesOk (run code jt cuts4 (cP 3).i (cP 3).S) (leafS4Ok 3 (cP 3)) = true := by
  rw [wkP3]; decide +kernel

theorem wkFl3_ok : leavesOk (run code jt cuts4 (cFl 3).i (cFl 3).S) (leafS4Ok 3 (cFl 3)) = true := by
  rw [wkFl3]; decide +kernel

theorem wkR3_ok : leavesOk (run code jt cuts4 (cR 3).i (cR 3).S) (leafS4Ok 3 (cR 3)) = true := by
  rw [wkR3]; decide +kernel

end

end ProverAsm.Layout.X64.Build
