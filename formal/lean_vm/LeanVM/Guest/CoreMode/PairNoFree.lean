/-
  LeanVM.Guest.CoreMode.PairNoFree

  The pairing check of a function whose advice has no hinted value's hint, decided with that walk.
-/

module

public import LeanVM.Guest.CoreMode.PairBits
public import LeanVM.Guest.Bridge.AlignSpec

/-!
# The pairing check with no hinted value

A function whose advice has no hinted value's hint (`Bridge.noKf`) pins nothing (`Bridge.pinOk_of_noKf`); its
generated pairing check decides that walk with its pairing (`pairOkN_of_BC`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Bridge LeanVM.Guest.Core
open LeanVM.Guest.Exec (Trie)

public section

/-- **`pairOk_of_BC`, its advice with no hinted value's hint**, one decision. -/
theorem pairOkN_of_BC {X : AlignCtx} {H : HCert} {O S : Trie Unit} {Ol Sl : List ℕ}
    {body : List Stmt} {c : CompiledFunction} {d : ℕ × ℕ × List (ℕ × List Prover.Exec.Hint)} (hO : O = offsT Ol)
    (hS : S = offsT Sl)
    (h : (pairOkB X H Ol Sl body (flatR c.chunks) d && noKf d) = true) :
    pairOk X H O S body c.code d = true ∧ noKf d = true := by
  rw [Bool.and_eq_true] at h
  exact ⟨pairOk_of_BC hO hS h.1, h.2⟩

end

end LeanVM.Guest.CoreMode
