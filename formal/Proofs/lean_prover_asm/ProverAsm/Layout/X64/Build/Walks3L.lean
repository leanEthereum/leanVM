module

public import ProverAsm.Layout.X64.Build.Walks3
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.Walks3
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The build fragment's third segment (S3): the walk from `c3L`

`wk3L` from `c3L`: the spare slots' loop again (`c3L`), or past it as `w3`; each leaf checked by `leaf3Ok c3L`. The
kernel checks the walk's literal leaves.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk_shared wk3L := run code jt cuts3 c3L.i c3L.S

theorem wk3L_ok : leavesOk (run code jt cuts3 c3L.i c3L.S) (leaf3Ok c3L) = true := by
  rw [wk3L]; decide +kernel

end

end ProverAsm.Layout.X64.Build
