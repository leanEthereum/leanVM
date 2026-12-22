/-
  LeanVM.Guest.MainTabs

  `main`'s obligation at its call of the raw leanPCS loop: the window table at `tabs`.
-/

module

public import LeanVM.Guest.Sound
import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main

/-!
# `main`'s window table (`MainTabsKnown`)

The raw leanPCS loop assumes the window table at its argument `tabs` (`tagTabs`), which the
opening's functions pass down to `level_positions`, so `main`'s cut before its call of the loop
hands it on (`VsAt.lean`). Its statements before the call but the last two do not return, and
those two are `tabs = g_squares·g^WIN_TAB_AT` (`main_takeTabs`); the window section of the
exponent table at `g_squares` is then the window table at `tabs`.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1

@[expose] public section

/-- `main`'s two statements before its call of the raw leanPCS loop: the constant
`g^WIN_TAB_AT`, then `tabs = g_squares·c`. -/
theorem main_takeTabs : (coreOf 1).body.take mainTabsAt = (coreOf 1).body.take (mainTabsAt - 2) ++
    [.atom (.const (.n mainTabsC) VerifySub.vsWinWord),
      .atom (.mul (.n mainTabs) (.n (val% «main» "g_squares")) (.n mainTabsC))] := by
  conv_lhs => rw [show mainTabsAt = mainTabsAt - 2 + 2 from rfl]
  rw [List.take_add]
  exact congrArg ((coreOf 1).body.take (mainTabsAt - 2) ++ ·) (B1.stmtsEqb_sound (by decide +kernel))

theorem main_noRetTabs : Stmt.noRetList ((coreOf 1).body.take (mainTabsAt - 2)) = true := by decide +kernel

/-- **`main`'s window table at its call of the raw leanPCS loop.** -/
theorem mainTabsKnown_proved : MainTabsKnown := by
  intro κ L σ hw hl
  rw [main_takeTabs, holdsList_append, holdsList_noRet _ main_noRetTabs] at hl
  have h2 := hl.2
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h2
  obtain ⟨hc, hm, -⟩ := h2
  rw [hm, hc, VerifySub.vsWinWord_eq]
  intro n hn
  rw [loadHolds_mul_gen_pow]
  exact hw n hn

end
end LeanVM.Guest.End
