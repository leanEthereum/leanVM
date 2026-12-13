/-
  Guest.Functions.Opening.QueriesWalk

  The path windows a walk dispatches on, from the run of windows `decode_query_windows` writes.
-/

module

public import Guest.Functions.Bits.QueryWindowsT
import Guest.Value.Bits

/-!
# The windows a walk dispatches on (`walk_path`)

A walk dispatches `match(log(w))` on each path window `w = wins[g^i]`, `wins` the pointer its
query's record holds. A window's bound comes from `decode_query_windows`' range checks, in another
function: the checker of the certificates takes it as an obligation on the records (`QWins`,
`WalkWindows.lean`), which `open_stacked` discharges from the decode (`WalkOsPre.lean`).
`winsP_of_run`: the run of a position's windows holds its path windows, each below `64`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters
open Common.Parameters

@[expose] public section

variable {rd : Reader}

/-- **The path windows of a position's run** (`decode_query_windows` writes it): each is `g^e`,
`e < 64`. -/
theorem winsP_of_run {d cd q : ℕ} {w : E}
    (h : FrameRun rd w (qwN d cd) fun i ↦ gen ^ qwVal d cd q i) : WinsP rd (d - cd) w := by
  intro i hi v hv
  have hi' : i < qwNp d cd := hi
  have hw : (qwWin d cd i).2 = 6 := by
    unfold qwWin
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  refine ⟨qwVal d cd q i, ?_, ?_⟩
  · unfold qwVal
    rw [hw]
    exact Nat.mod_lt _ (by decide)
  · exact (h.2 i (by unfold qwN; omega) v hv.2).trans (gen_pow_eq_ofK _)

end
end LeanVM.Guest.Functions
