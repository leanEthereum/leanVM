module

public import ProverAsm.Layout.X64.Build.WalkGen
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.WalkGen
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The memory image's dispatch (D4): its walks and edge checks

`leafD4Ok` (`leafGen` over D4's cuts) checks every leaf of a walk from D4's start (`c5`), the small memory's fill
(`cP4`, `cL4`, `cC4`, `cG4`), the dispatch (`cS4`, `cJ4`, the wake loop `cWH4`, `cWP4`, `cWF4`) and the closure's
direct call's return (`cR4`): a stop, an edge to D4's next cut or to S5's start `c6`, or a call (the closure,
`drain`, the futex wake) returning to its cut.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- D4's calls: the memory image's closure (RDI the job's environment, RSI `0`, RDX the tasks), `drain` (RDI the
`Pool`, the callee writes the `Pool`'s first `256` bytes), the futex wake through `syscall`. -/
def callD4 (A : Cut2) (l : Label) (r : Nat) (S : SState) : Bool :=
  if l == memClosure && r == 2336 then
    S.reg .rdi == some (.ptr 0 1352) && S.reg .rsi == some (.lit 0) && S.reg .rdx == some tasks4 &&
      callGen [] [] A cR4 S
  else if l == ProverAsm.Runtime.drainLabel && r == 2232 then
    S.reg .rdi == some (.var 83) && callGen [] [(rPool, 0, 256)] A cJ4 S
  else if l == "syscall" && r == 3465 then
    S.reg .rdi == some (.lit 202) && S.reg .rdx == some (.lit 129) && callGen [] [] A cWF4 S
  else false

/-- **A leaf of a walk of D4 from `A`**, its edge's aliases holding (`alEdge`), a stop only at a panic
(`stopPanic`). -/
def leafD4Ok (A : Cut2) (lf : Leaf) : Bool :=
  leafGen cutD4 callD4 [] A lf && alEdge cutD4 A lf && stopPanic (panicsD4 A) lf

sym_walk_shared wkD4 := run code jt cutsD4 c5.i c5.S
sym_walk_shared wkPD4 := run code jt cutsD4 cP4.i cP4.S
sym_walk_shared wkLD4 := run code jt cutsD4 cL4.i cL4.S
sym_walk_shared wkCD4 := run code jt cutsD4 cC4.i cC4.S
sym_walk_shared wkGD4 := run code jt cutsD4 cG4.i cG4.S
sym_walk_shared wkSD4 := run code jt cutsD4 cS4.i cS4.S
sym_walk_shared wkJD4 := run code jt cutsD4 cJ4.i cJ4.S
sym_walk_shared wkRD4 := run code jt cutsD4 cR4.i cR4.S
sym_walk_shared wkWHD4 := run code jt cutsD4 cWH4.i cWH4.S
sym_walk_shared wkWPD4 := run code jt cutsD4 cWP4.i cWP4.S
sym_walk_shared wkWFD4 := run code jt cutsD4 cWF4.i cWF4.S

/-! ## The edge checks, each in the module of its walk -/

theorem wkD4_ok : leavesOk (run code jt cutsD4 c5.i c5.S) (leafD4Ok c5) = true := by
  decide +kernel

theorem wkPD4_ok : leavesOk (run code jt cutsD4 cP4.i cP4.S) (leafD4Ok cP4) = true := by
  decide +kernel

theorem wkLD4_ok : leavesOk (run code jt cutsD4 cL4.i cL4.S) (leafD4Ok cL4) = true := by
  decide +kernel

theorem wkCD4_ok : leavesOk (run code jt cutsD4 cC4.i cC4.S) (leafD4Ok cC4) = true := by
  decide +kernel

theorem wkGD4_ok : leavesOk (run code jt cutsD4 cG4.i cG4.S) (leafD4Ok cG4) = true := by
  decide +kernel

theorem wkSD4_ok : leavesOk (run code jt cutsD4 cS4.i cS4.S) (leafD4Ok cS4) = true := by
  decide +kernel

theorem wkJD4_ok : leavesOk (run code jt cutsD4 cJ4.i cJ4.S) (leafD4Ok cJ4) = true := by
  decide +kernel

theorem wkRD4_ok : leavesOk (run code jt cutsD4 cR4.i cR4.S) (leafD4Ok cR4) = true := by
  decide +kernel

theorem wkWHD4_ok : leavesOk (run code jt cutsD4 cWH4.i cWH4.S) (leafD4Ok cWH4) = true := by
  decide +kernel

theorem wkWPD4_ok : leavesOk (run code jt cutsD4 cWP4.i cWP4.S) (leafD4Ok cWP4) = true := by
  decide +kernel

theorem wkWFD4_ok : leavesOk (run code jt cutsD4 cWF4.i cWF4.S) (leafD4Ok cWF4) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
