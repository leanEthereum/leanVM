/-
  LeanVM.Guest.B1.VerifySub.H.KidsB

  `verify_sub`'s exponent tables and `g_power_of_word`, placed within its bound.
-/

module

public import LeanVM.Guest.B1.VerifySub.H.Kids
public import LeanVM.Guest.Budget.Bounded
import LeanVM.Guest.B1.Bits.GPower
import LeanVM.Guest.B1.Fwd.PureIn
public import LeanVM.Guest.Data.NameStrings

/-!
# The plain callees, bounded

`winTabs_vsExp`: the caller's exponent tables (`vsExpLin`) hold the window table.
`g_power_of_word` (`vs_gpw_completeAtB`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The exponent tables' layout holds their words. -/
theorem expTab_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    ExpTables rd (ptr sqE) ∧ ExpWinTab rd (ptr sqE) ∧ ExpSplitTab rd (ptr sqE) :=
  (expTabAll_iff rd _).2 fun o ho ↦ by
    have := h _ List.mem_cons_self o (by rw [length_expTabAllWords]; exact ho)
    simpa [expTabAllWords] using this

theorem winTabs_vsExp {rd : Reader} {sqE : ℕ} (h : Main.MemL rd (vsExpLin sqE)) :
    WinTabs rd (ptr sqE * gen ^ winTabAt) :=
  fun n hn ↦ (loadHolds_mul_gen_pow rd _ _ _ _).2 ((expTab_vsExp h).2.1 n hn)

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
end LeanVM.Guest.B1.VerifySub
