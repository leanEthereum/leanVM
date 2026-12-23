module

public import ProverAsm.Layout.X64.Build.D5Walks
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D5Walks
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The build's end (S6): its walks and edge checks

`leafS6Ok` (`leafGen` over S6's cuts) checks every leaf of a walk from S6's start `c7` to the fragment's stop `c8`:
the windows', `g_powers`', the pages', their `Vec`'s and the unconstrained reads' `free`s and the execution's
`memcpy`, each returning to its cut.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The moved execution's words after the `memcpy`, ghosts 264 to 268. -/
def resM7 : List (Nat × Nat × Nat) := [(0, 488, 264), (0, 496, 265), (0, 504, 266), (0, 520, 267), (0, 528, 268)]

/-- S6's calls: the `free`s (RDI the windows, `g_powers`' buffer, a page, the pages' buffer, the reads' buffer) and
the `memcpy` of the execution's 296 bytes into `480(%rsp)`. -/
def callS6 (A : Cut2) (l : Label) (r : Nat) (S : SState) : Bool :=
  if l == "free" && r == 2586 then S.reg .rdi == some (.ptr rWin 0) && callGen [] [] A cF7 S
  else if l == "free" && r == 2624 then S.reg .rdi == some (.var 22) && callGen [] [] A cG7 S
  else if l == "memcpy" && r == 2632 then
    S.reg .rdi == some (.ptr 0 488) && S.reg .rsi == some (.ptr 1 0) && S.reg .rdx == some (.lit 296) &&
      callGen resM7 [(0, 488, 784)] A cM7 S
  else if l == "free" && r == 2643 then S.reg .rdi == some (.load rN 0 8) && callGen [] [] A cPf7 S
  else if l == "free" && r == 2650 then S.reg .rdi == some (.var 265) && callGen [] [] A cV7 S
  else if l == "free" && r == 2655 then S.reg .rdi == some (.var 268) && callGen [] [] A cU7 S
  else false

/-- **A leaf of a walk of S6 from `A`.** -/
def leafS6Ok (A : Cut2) (lf : Leaf) : Bool := leafGen cut6 callS6 [] A lf

sym_walk_shared wk7 := run code jt cuts6 c7.i c7.S
sym_walk_shared wkF7 := run code jt cuts6 cF7.i cF7.S
sym_walk_shared wkG7 := run code jt cuts6 cG7.i cG7.S
sym_walk_shared wkM7 := run code jt cuts6 cM7.i cM7.S
sym_walk_shared wkP7 := run code jt cuts6 cP7.i cP7.S
sym_walk_shared wkPf7 := run code jt cuts6 cPf7.i cPf7.S
sym_walk_shared wkV7 := run code jt cuts6 cV7.i cV7.S
sym_walk_shared wkU7 := run code jt cuts6 cU7.i cU7.S

/-! ## The edge checks, each in the module of its walk -/

theorem wk7_ok : leavesOk (run code jt cuts6 c7.i c7.S) (leafS6Ok c7) = true := by
  decide +kernel

theorem wkF7_ok : leavesOk (run code jt cuts6 cF7.i cF7.S) (leafS6Ok cF7) = true := by
  decide +kernel

theorem wkG7_ok : leavesOk (run code jt cuts6 cG7.i cG7.S) (leafS6Ok cG7) = true := by
  decide +kernel

theorem wkM7_ok : leavesOk (run code jt cuts6 cM7.i cM7.S) (leafS6Ok cM7) = true := by
  decide +kernel

theorem wkP7_ok : leavesOk (run code jt cuts6 cP7.i cP7.S) (leafS6Ok cP7) = true := by
  decide +kernel

theorem wkPf7_ok : leavesOk (run code jt cuts6 cPf7.i cPf7.S) (leafS6Ok cPf7) = true := by
  decide +kernel

theorem wkV7_ok : leavesOk (run code jt cuts6 cV7.i cV7.S) (leafS6Ok cV7) = true := by
  decide +kernel

theorem wkU7_ok : leavesOk (run code jt cuts6 cU7.i cU7.S) (leafS6Ok cU7) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
