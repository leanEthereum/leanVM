/-
  LeanVM.Guest.WinOkOf

  Every window of every function passes the main walk's check (`Checked.all_ok`), for the windowed
  completeness proofs that read more of it than its static checks.
-/

module

public import LeanVM.Guest.Checked
public import LeanVM.Guest.SoundFacts

namespace LeanVM.Guest.End

open LeanVM.Guest.Check

@[expose] public section

theorem winOk_of {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    ∀ i ≤ (certOf j).cuts.length, checkWin glob (fnOf j) (coreOf j) (certOf j) (j == 1) i = true :=
  Checked.all_ok j h1 h2

end

end LeanVM.Guest.End
