/-
  LeanVM.Guest.WalkWindows

  The windows the opening's Merkle walks dispatch on, for the checker's semantic relations
  (`Glob.sem`, `WalkTags.lean`): definitions only, apart from B1's proofs.
-/

module

public import LeanVM.Guest.Core
public import LeanVM.Guest.QueryRecord
public import Statement.Field

/-!
# The walk's windows

A position of shape `(d, cd)` is hinted in `qwN d cd` windows (`qwWin`: offset and width; the
path's six bits at a time, then the cap leaf's index), written by `decode_query_windows`
(`lean_ethereum.py`), which stores the pointer to query `j`'s run of windows in the query's
record, at `queries[g^(qWins + j)]`.

A walk (`walk_path`, inline in `opening_first` and in `opening_queries`' loops) opens the query a
hinted, range-checked slot names and dispatches on its path windows, `pwN pd` of them at path
depth `pd = d - cd`, each read through the record's pointer. `QWins` is what those dispatches
need of the records: the functions on the way from `open_stacked` assume it of their `queries`
and `n_last` (`qwTag`, `lqTag`).

They are defined here so that the check context (`Glob`), and with it the kernel-checked
certificates and the decoder's table checks, do not import B1 (`B1/Bits/QueryWindowsT.lean`
re-exports them).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- The path windows of a position: `(d - cd) / 6`. -/
def qwNp (d cd : ℕ) : ℕ := (d - cd) / 6

/-- The windows of a position: the path's, then the cap leaf's index. -/
def qwN (d cd : ℕ) : ℕ := qwNp d cd + 1

/-- Window `i` of a position: its offset and width. -/
def qwWin (d cd i : ℕ) : ℕ × ℕ :=
  if i = qwNp d cd then (d - cd, cd) else (6 * i, 6)

/-- The path windows of a path of depth `pd`, six levels each. -/
def pwN (pd : ℕ) : ℕ := pd / 6

/-- The path windows at `w` of a path of depth `pd`: window `i`, if read, is `g^e`, `e < 64`. -/
def WinsP (rd : Reader) (pd : ℕ) (w : E) : Prop :=
  ∀ i < pwN pd, ∀ v, LoadHolds rd w i v → ∃ e < 64, v = ofK (addressOfIndex e)

/-- **The records below `N` hold pointers to path windows**: for `N = g^m` and `e ≤ m`, the
window pointer of the record at `t·g^e`, if read, names path windows. -/
def QWins (rd : Reader) (pd : ℕ) (t N : E) : Prop :=
  ∀ m e : ℕ, N = gen ^ m → m < 2 ^ 33 → e ≤ m → ∀ w, LoadHolds rd t (qWins + e) w → WinsP rd pd w

end
end LeanVM.Guest.B1
