/-
  Aggregation.Guest.B2C.SplitPre

  What every group of arms of a split window computes alike, computed once per window.
-/

module

public import Aggregation.Guest.CheckWinC

/-!
# A split window's common part, once

A window of one `match` is checked by groups of its arms, each in its own kernel evaluation
(`Check.checkWinS`). Every group of a window starts alike: the window's executor run
(`execWinCS`) and its index, the window's statements, and the links of its segments. `winPre j i`
is that part. `win_lit` (`B2C/WinLit.lean`, the executor run in compiled code) writes it once per
window as a value the kernel checked (`Checked/X{j}_{i}`), and each group's check starts from the
value (`Check.checkWinSP`, `CheckSplit.lean`).
-/

namespace LeanVM.Guest.B2C

open LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-- What every group of window `i` of function `j` computes alike. -/
structure WinPre where
  /-- The executor's segments on the window. -/
  segs : List Exec.Seg
  /-- Their index. -/
  idx : Trie Exec.Seg
  /-- The window's statements. -/
  wst : List Core.Stmt
  /-- The links of the segments. -/
  lw : Bool

/-- The executor's segments on window `i` of function `j`, from its start and, entered, its other
arms. -/
noncomputable def winSegs (j i : ℕ) : List Exec.Seg :=
  (execWinCS (certOf j).facts (fnOf j) ((certOf j).cutAt i).J ((certOf j).cutAt i).env
    (((certOf j).succAt i).drop 1) ((certOf j).endAt (fnOf j) i)).segs

/-- **What every group of window `i` of function `j` computes alike.** -/
noncomputable def winPre (j i : ℕ) : WinPre :=
  ⟨winSegs j i, index (winSegs j i), (certOf j).stmtsAt (coreOf j) i,
    linkedWeak (index (winSegs j i)) (winSegs j i)
      (bif Nat.blt i (certOf j).cuts.length then ((certOf j).cutAt (i + 1)).J else 0)
      (bif Nat.blt i (certOf j).cuts.length then envOf ((certOf j).cutAt (i + 1)).env else .nil)⟩

end
end LeanVM.Guest.B2C
