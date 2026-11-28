/-
  LeanVM.Guest.B2C.CplAll

  Every compiled function's completeness, from the kernel's checks.
-/

module

public import LeanVM.Guest.B2C.CplOk
public import LeanVM.Guest.B2C.CplComp
public import LeanVM.Guest.B2C.CplSites
public import LeanVM.Guest.B2C.Cplw
public import LeanVM.Guest.SoundFacts

/-!
# Every function's completeness

`cplOk_all`: each compiled function's `CplOk`, from the kernel's checks of its windows
(`Cplw.cplWinOk_all`) through the walk's composition (`cpl_run`, `lastBody`, `sitesApart_of`).
It is where the completeness checks enter: the proofs that use them read `CplOk` alone.
-/

namespace LeanVM.Guest.B2C

open LeanVM.Guest LeanVM.Guest.Memory

@[expose] public section

/-- **A function the window checks accept is complete.** -/
theorem cplOk_of_win {j : ℕ} (h1 : 1 ≤ j) (hj : j < nFns) (hok : CplWinOk j) : CplOk j where
  run := cpl_run h1 hj hok (End.winOk_of h1 hj) (End.certOf_pows_ok j)
  last := lastBody hok (End.winOk_of h1 hj)
  sites _ _ _ hw := sitesApart_of hok (End.winOk_of h1 hj) hw

/-- **Every compiled function is complete.** -/
theorem cplOk_all : ∀ j, 1 ≤ j → j < nFns → CplOk j :=
  fun j h1 hj ↦ cplOk_of_win h1 hj (Cplw.cplWinOk_all j h1 hj)

end
end LeanVM.Guest.B2C
