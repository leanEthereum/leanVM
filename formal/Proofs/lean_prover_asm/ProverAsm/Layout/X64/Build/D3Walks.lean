module

public import ProverAsm.Layout.X64.Build.D3Cuts
public import ProverAsm.Layout.X64.Build.Walks3
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D3Cuts
public meta import ProverAsm.Layout.X64.Build.Walks3
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `write_committed`'s `run` dispatch (D3): its walks and edge checks

- `wkD3` from `cD3`: `IN_TASK` set (else `panic_fmt`), then the serial `for_each` (to `c4`), or the publication and
  a workers' array of one (to `drain`'s call `cS3`), of more (the wake loop `cWH3`), or of none
  (`slice_index_fail`);
- `wkWH3`, `wkWP3`, `wkWF3`: the wake loop, a parked started worker (its parker word), the futex wake;
- `wkS3`: `drain`'s call; `wkJ3` from `cJ3`: the join, to `c4`.

`leafD3Ok` checks every leaf of a walk: a stop call, an edge to a cut of D3 or to `c4`, or a call (`for_each`,
`drain`, the futex wake through `syscall`'s GOT slot) returning to its cut, every write in the walk's ranges and every
range of the source covered at the target.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The edges' ghosts -/

/-- The wake loop's limit `24 (T - 1)`, as RBX holds it. -/
def limS3 : Sym :=
  .bin .add .W64 (.lit 18446744073709551592)
    (.bin .add .W64 (.bin .shl .W64 nThreads (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 nThreads (.lit 3)) (.lit 2)))

/-- `cD3` to the wake loop's head: worker `1`, the counter `0`, the limit. -/
def σDW3 : List (Nat × Sym) := [(216, .bin .add .W64 (.var 86) (.lit 24)), (217, .lit 0), (218, limS3)]

/-- The wake loop's next head: the next worker, the counter `24` more. -/
def σWW3 : List (Nat × Sym) :=
  [(216, .bin .add .W64 (.bin .add .W64 (.var 86) (.var 217)) (.lit 48)), (217, .bin .add .W64 (.lit 24) (.var 217))]

/-- The head to a parked started worker: its thread's handle, and its parker word. -/
def σWP3 : List (Nat × Sym) := [(219, .load rW 0 8), (220, .bin .add .W64 (.load rW 0 8) (.lit 40))]

/-- A walk's writes from `A`: S3's ranges, and a parked worker's parker word. -/
def limD3 (A : Cut2) : List (Nat × Nat × Nat) :=
  if A.i == 2319 then c3.dirty ++ [(rW + 1, 0, 4)] else c3.dirty

/-- An edge from `A` to `B` with the ghosts `σ`, `B`'s regions from `p` new. -/
def edgeD3 (σ : List (Nat × Sym)) (A B : Cut2) (p : Nat) (S : SState) : Bool :=
  edgeOk2 σ A B p S (limD3 A) && (A.dirty ++ c3.dirty).all (covered σ [] A B)

/-- The edge's ghosts to the wake loop's head: worker `1` from `cD3`, else the next worker. -/
def σToW (A : Cut2) : List (Nat × Sym) := if A.i == 1856 then σDW3 else σWW3

/-- **A leaf of a walk of D3 from `A`.** -/
def leafD3Ok (A : Cut2) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    if stopSites.contains j then lf.S.reg .rsp == some (.ptr 0 8)
    else if j == 1930 then edgeD3 [] A cS3 rs3.length lf.S
    else if j == 2311 then edgeD3 (σToW A) A cWH3 rs3.length lf.S
    else if j == 2319 then edgeD3 σWP3 A cWP3 (rW + 1) lf.S
    else if j == 2009 then edgeD3 [] A c4 rs3.length lf.S
    else false
  | .call l r =>
    lf.S.reg .rsp == some (.ptr 0 0) &&
    if l == forEachRunLabel && r == 2009 then
      lf.S.reg .rdi == some (.ptr 0 936) && lf.S.reg .rsi == some (.lit 0) && lf.S.reg .rdx == some (.var 213) &&
        callOk2 [] [] [] A c4 rs3.length lf.S (limD3 A) [] [] && (A.dirty ++ c3.dirty).all (covered [] [] A c4)
    else if l == ProverAsm.Runtime.drainLabel && r == 1934 then
      lf.S.reg .rdi == some (.var 83) &&
        callOk2 [] [] [] A cJ3 rs3.length lf.S (limD3 A) [(rPool, 0, 256)] [] &&
        (A.dirty ++ c3.dirty ++ [(rPool, 0, 256)]).all (covered [] [] A cJ3)
    else if l == "syscall" && r == 2330 then
      lf.S.reg .rdi == some (.lit 202) && lf.S.reg .rdx == some (.lit 129) &&
        callOk2 [] [] [] A cWF3 rs3.length lf.S (limD3 A) [] [] && (A.dirty ++ c3.dirty).all (covered [] [] A cWF3)
    else false
  | _ => false

sym_walk_shared wkD3 := run code jt cutsD3 cD3.i cD3.S
sym_walk_shared wkWH3 := run code jt cutsD3 cWH3.i cWH3.S
sym_walk_shared wkWP3 := run code jt cutsD3 cWP3.i cWP3.S
sym_walk_shared wkWF3 := run code jt cutsD3 cWF3.i cWF3.S
sym_walk_shared wkS3 := run code jt cutsD3 cS3.i cS3.S
sym_walk_shared wkJ3 := run code jt cutsD3 cJ3.i cJ3.S

/-! ## The edge checks, each in the module of its walk -/

theorem wkD3_ok : leavesOk (run code jt cutsD3 cD3.i cD3.S) (leafD3Ok cD3) = true := by
  rw [wkD3]; decide +kernel

theorem wkWH3_ok : leavesOk (run code jt cutsD3 cWH3.i cWH3.S) (leafD3Ok cWH3) = true := by
  rw [wkWH3]; decide +kernel

theorem wkWP3_ok : leavesOk (run code jt cutsD3 cWP3.i cWP3.S) (leafD3Ok cWP3) = true := by
  rw [wkWP3]; decide +kernel

theorem wkWF3_ok : leavesOk (run code jt cutsD3 cWF3.i cWF3.S) (leafD3Ok cWF3) = true := by
  rw [wkWF3]; decide +kernel

theorem wkS3_ok : leavesOk (run code jt cutsD3 cS3.i cS3.S) (leafD3Ok cS3) = true := by
  rw [wkS3]; decide +kernel

theorem wkJ3_ok : leavesOk (run code jt cutsD3 cJ3.i cJ3.S) (leafD3Ok cJ3) = true := by
  rw [wkJ3]; decide +kernel

end

end ProverAsm.Layout.X64.Build
