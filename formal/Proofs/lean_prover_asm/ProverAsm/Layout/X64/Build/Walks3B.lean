module

public import ProverAsm.Layout.X64.Build.Walks3
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Walks3
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The build fragment's third segment (S3): the walk from `c3B`

`wk3B` from `c3B`: `block_lanes_into`'s result read, to `cD3`; each leaf checked by `leaf3Ok c3B`. The kernel checks
the walk's literal leaves.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk_shared wk3B := run code jt cuts3 c3B.i c3B.S

theorem wk3B_ok : leavesOk (run code jt cuts3 c3B.i c3B.S) (leaf3Ok c3B) = true := by
  rw [wk3B]; decide +kernel

end

end ProverAsm.Layout.X64.Build
