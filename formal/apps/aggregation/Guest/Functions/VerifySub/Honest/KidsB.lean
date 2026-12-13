/-
  Guest.Functions.VerifySub.Honest.KidsB

  `verify_sub`'s exponent tables and `g_power_of_word`, placed within its bound.
-/

module

public import Guest.Functions.VerifySub.Honest.Kids
public import Guest.CompletenessBounds.Bounded
import Guest.Functions.Bits.GPower
import Guest.Functions.ForwardEval.PureIn
public import Guest.Data.NameStrings

/-!
# The plain callees, bounded

`winTabs_vsExp`: the caller's exponent tables (`vsExpLin`) hold the window table.
`g_power_of_word` (`vs_gpw_completeAtB`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.Parameters Common.Transcript
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem winTabs_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    WinTabs rd (ptr sqE * gen ^ winTabAt) := by
  have hr : ∀ o < 3052, LoadHolds rd (ptr sqE) o (expTabWord o) := by
    intro o ho
    have := h _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this
  have hw := ((expTabAll_iff rd _).2 hr).2.1
  exact fun n hn ↦ (loadHolds_mul_gen_pow rd _ _ _ _).2 (hw n hn)

theorem vs_gpw_pure : coreProgram.PureIn [fn_idx% «g_power_of_word»] :=
  Tables.pureIn_of_pureInB (by decide +kernel)

/-- **`g_power_of_word`, placed, within its words.** -/
theorem vs_gpw_completeAtB (κ : ℕ) (Lin : Main.Layout) {n : ℕ} (hn : n < 2 ^ 6) {Bg : ℕ}
    (hg : TotalLe coreProgram fs fn_idx% «g_power_of_word» fun _ ↦ Bg) :
    CompleteAtB fs cert κ fn_idx% «g_power_of_word» Lin [eOfNat n] (Returns [gen ^ n]) Bg :=
  completeAt_of_rel_pureB (B := fun _ ↦ Bg) vs_gpw_pure (List.mem_singleton_self _)
    (fun rd _ ↦ (g_power_of_word_holds rd [eOfNat n] [gen ^ n]).2
      (show ∃ m < 2 ^ 6, eOfNat n = eOfNat m ∧ [gen ^ n] = [gen ^ m] from ⟨n, hn, rfl, rfl⟩)) κ hg

end
end LeanVM.Guest.Functions.VerifySub
