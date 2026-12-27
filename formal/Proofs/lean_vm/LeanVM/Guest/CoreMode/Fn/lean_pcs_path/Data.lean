/-
  LeanVM.Guest.CoreMode.Fn.lean_pcs_path.Data

  `lean_pcs_path`'s own routing data (`CoreMode/FnReg.lean`): its semantic contract, the cells of the
  record chain and behind the records' pointers (`CoreMode/Fam/LeanPcsRecDefs.lean`), with
  `shake_window`'s and `shake_part`'s, whose runs its record names.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LeanPcsRecDefs
public import LeanVM.Guest.B1.LeanPcs.PathT

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_path

open LeanVM.Guest LeanVM.Core
open LeanVM.Guest.B1.LeanPcs

@[expose] public section

/-- Its specialisations, each with its tie and its window count. -/
def rows : List (FnId × ℕ × ℕ) := leanPcsPathNames.zip leanPcsPathShapes

/-- **Its semantic contracts** (`FnReg.semOf`): each specialisation's (`leanPcsPathSem`), each
`shake_window`'s of `QW` levels and each `shake_part`'s of its part's levels (`shakeSem`). -/
def sems : List (FnId × SemC) :=
  rows.map (fun p ↦ (p.1, leanPcsPathSem p.2.2)) ++ shakeWindowNames.map (·, shakeSem qw) ++
    shakePartNames.zipIdx.map fun p ↦ (p.1, shakeSem (partLevels p.2))

/-- **A specialisation's ghost words** (`CoreMode.vgK`), values of its body: under a tie `c ≥ 3` the
hinted owner and the owner's run of the window the paths part in, read from the owner's record; then
the pointers it loads from the records, its own windows (`rec[REC_WINS]`), past the first tie the
windows of the record before (`prev[REC_WINS]`), and the leaf of the record before
(`prev[REC_LEAF]`, the tie `2`) or the owner's windows (`orec[REC_WINS]`, a tie `c ≥ 3`). -/
def pathGhosts (c w : ℕ) : List ℕ :=
  if c = 0 then [ppWins.idx] else if c = 1 then [ppWins.idx, ppF + 1]
  else if c = 2 then [ppWins.idx, ppF, ppSameA w + 2]
  else [ppOwner (c - 3), ppMergeY (c - 3) w, ppWins.idx, ppF, ppOwins (c - 3)]

/-- **The runs a specialisation may have exempt at entry**, one cell each, over its ghost words
(`pathGhosts`, from slot `8`): the cells `0 .. w` behind its own windows pointer; behind the windows
pointer of the record before, the cap leaf's index (the tie `1`), the cells `0 .. w` (the tie `2`)
or the parting window's and those above it (a tie `c ≥ 3`); the leaf's three cells behind the leaf
pointer of the record before (the tie `2`); and under the tie `3 + d` the cells it reads of its
owner's record and run (`leanPcsXpre`) and the parting window's and those above it behind the owner's
windows pointer. -/
def pathXpre (c w : ℕ) (q : CRun) : Bool :=
  if c < 3 then
    ptrXpre 8 0 w q || (Nat.beq c 1 && ptrXpre 9 w w q) ||
        (Nat.beq c 2 && (ptrXpre 9 0 w q || ptrXpre 10 0 2 q))
  else
    leanPcsXpre (ppI w (c - 3)) (ppB (c - 3)) q || ptrXpre 10 0 w q || ptrXpre 11 (ppI w (c - 3)) w q ||
      ptrXpre 12 (ppI w (c - 3)) w q

/-- **Their obligations are proved by hand** (`CoreMode.semB`): each specialisation with the cells
behind its records' pointers and, in a merge, its owner's cells exempt at entry, the shake functions
with no run exempt. -/
def semFns : List (FnId × (CRun → Bool) × (CRun → Bool)) :=
  rows.map (fun p ↦ (p.1, pathXpre p.2.1 p.2.2, fun _ ↦ false)) ++
    (shakeWindowNames ++ shakePartNames).map (·, (fun _ ↦ false), fun _ ↦ false)

/-- **The paths' ghost words** (`CoreMode.vgK`), values of their bodies (`pathGhosts`). The cells
read through them are the semantic precondition's (`CFun.xpre`). -/
def vgLoops : List (FnId × List ℕ) := rows.map fun p ↦ (p.1, pathGhosts p.2.1 p.2.2)

/-- **The merged paths' divisors, nonzero** (`CoreMode.coreNzs`): at a parting bit `b` neither the
lowest nor the top one of its window, the window's bits above `b` as a power of `g`, `upper` squared
`b + 1` times, which the window is divided by. -/
def nzs : List (FnId × V) :=
  (rows.filter fun p ↦
      decide (3 ≤ p.2.1) && !(ppB (p.2.1 - 3) == 0) && !(ppB (p.2.1 - 3) + 1 == qw)).map fun p ↦
    (p.1, .n (ppMergeX (p.2.1 - 3) p.2.2 + ppB (p.2.1 - 3)))

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_path
