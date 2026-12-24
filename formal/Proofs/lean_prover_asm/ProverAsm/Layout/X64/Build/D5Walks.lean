module

public import ProverAsm.Layout.X64.Build.D4Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D4Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The bytecode counters' dispatch (S5 and D5): their walks and edge checks

`leafD5Ok` (`leafGen` over S5's and D5's cuts, the `div`s at 2404, 2409, 2439, 2445, 2706 and 2715) checks every
leaf of a walk: from S5's start `c6` to the first `div`, then on from the state each leaves (`afterDiv5`) to the
width (`cW5`), from there to the second `div` and on to the dispatch's start `cT5`; from `cT5` the inline closure
(`cI5`, to its `div`, then on to the slots' cuts `cJ5a`, `cJ5b`) or the dispatch (`cS5`, `cJ5`, the wake loop),
each to S6's start `c7`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- D5's calls: `drain` (RDI the `Pool`), the futex wake through `syscall`. -/
def callD5 (A : Cut2) (l : Label) (r : Nat) (S : SState) : Bool :=
  if l == ProverAsm.Runtime.drainLabel && r == 2508 then
    S.reg .rdi == some (.var 83) && callGen [] [(rPool, 0, 256)] A cJ5 S
  else if l == "syscall" && r == 2789 then
    S.reg .rdi == some (.lit 202) && S.reg .rdx == some (.lit 129) && callGen [] [] A cWF5 S
  else false

/-- S5's and D5's `div`s. -/
def divs5 : List Nat := [2404, 2409, 2439, 2445, 2706, 2715]

/-- **A leaf of a walk of S5 or D5 from `A`**, a stop only at a panic (`stopPanic`). -/
def leafD5Ok (A : Cut2) (lf : Leaf) : Bool := leafGen cutD5 callD5 divs5 A lf && stopPanic (panicsD5 A) lf

/-- The state a `div` leaves: RAX and RDX the ghosts 250 and 251, the flags unknown. -/
def afterDiv5 (S : SState) : SState :=
  ((S.setReg .rax (some (.var 250))).setReg .rdx (some (.var 251))).setFlags unknownFlags

sym_walk wk6 := run code jt cutsD5 c6.i c6.S
sym_walk_shared wk6q := run code jt cutsD5 2405 (afterDiv5 wk6.S2)
sym_walk_shared wk6l := run code jt cutsD5 2410 (afterDiv5 wk6.S1)
sym_walk wkW5 := run code jt cutsD5 cW5.i cW5.S
sym_walk_shared wkW5q := run code jt cutsD5 2440 (afterDiv5 wkW5.S1)
sym_walk_shared wkW5l := run code jt cutsD5 2446 (afterDiv5 wkW5.S0)
sym_walk wkI5 := run code jt cutsD5 cI5.i cI5.S
sym_walk_shared wkI5q := run code jt cutsD5 2707 (afterDiv5 wkI5.S2)
sym_walk_shared wkI5l := run code jt cutsD5 2716 (afterDiv5 wkI5.S1)
sym_walk_shared wkT5 := run code jt cutsD5 cT5.i cT5.S
sym_walk_shared wkS5 := run code jt cutsD5 cS5.i cS5.S
sym_walk_shared wkJ5 := run code jt cutsD5 cJ5.i cJ5.S
sym_walk_shared wkWH5 := run code jt cutsD5 cWH5.i cWH5.S
sym_walk_shared wkWP5 := run code jt cutsD5 cWP5.i cWP5.S
sym_walk_shared wkWF5 := run code jt cutsD5 cWF5.i cWF5.S
sym_walk_shared wkJ5a := run code jt cutsD5 cJ5a.i cJ5a.S
sym_walk_shared wkJ5b := run code jt cutsD5 cJ5b.i cJ5b.S

/-! ## The edge checks, each in the module of its walk -/

theorem wkT5_ok : leavesOk (run code jt cutsD5 cT5.i cT5.S) (leafD5Ok cT5) = true := by
  decide +kernel

theorem wkS5_ok : leavesOk (run code jt cutsD5 cS5.i cS5.S) (leafD5Ok cS5) = true := by
  decide +kernel

theorem wkJ5_ok : leavesOk (run code jt cutsD5 cJ5.i cJ5.S) (leafD5Ok cJ5) = true := by
  decide +kernel

theorem wkWH5_ok : leavesOk (run code jt cutsD5 cWH5.i cWH5.S) (leafD5Ok cWH5) = true := by
  decide +kernel

theorem wkWP5_ok : leavesOk (run code jt cutsD5 cWP5.i cWP5.S) (leafD5Ok cWP5) = true := by
  decide +kernel

theorem wkWF5_ok : leavesOk (run code jt cutsD5 cWF5.i cWF5.S) (leafD5Ok cWF5) = true := by
  decide +kernel

theorem wkJ5a_ok : leavesOk (run code jt cutsD5 cJ5a.i cJ5a.S) (leafD5Ok cJ5a) = true := by
  decide +kernel

theorem wkJ5b_ok : leavesOk (run code jt cutsD5 cJ5b.i cJ5b.S) (leafD5Ok cJ5b) = true := by
  decide +kernel

theorem wk6_ok : leavesOk (run code jt cutsD5 c6.i c6.S) (leafD5Ok c6) = true := by
  decide +kernel

theorem wk6q_ok : leavesOk (run code jt cutsD5 2405 (afterDiv5 wk6.S2)) (leafD5Ok c6) = true := by
  decide +kernel

theorem wk6l_ok : leavesOk (run code jt cutsD5 2410 (afterDiv5 wk6.S1)) (leafD5Ok c6) = true := by
  decide +kernel

theorem wkW5_ok : leavesOk (run code jt cutsD5 cW5.i cW5.S) (leafD5Ok cW5) = true := by
  decide +kernel

theorem wkW5q_ok : leavesOk (run code jt cutsD5 2440 (afterDiv5 wkW5.S1)) (leafD5Ok cW5) = true := by
  decide +kernel

theorem wkW5l_ok : leavesOk (run code jt cutsD5 2446 (afterDiv5 wkW5.S0)) (leafD5Ok cW5) = true := by
  decide +kernel

theorem wkI5_ok : leavesOk (run code jt cutsD5 cI5.i cI5.S) (leafD5Ok cI5) = true := by
  decide +kernel

theorem wkI5q_ok : leavesOk (run code jt cutsD5 2707 (afterDiv5 wkI5.S2)) (leafD5Ok cI5) = true := by
  decide +kernel

theorem wkI5l_ok : leavesOk (run code jt cutsD5 2716 (afterDiv5 wkI5.S1)) (leafD5Ok cI5) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
