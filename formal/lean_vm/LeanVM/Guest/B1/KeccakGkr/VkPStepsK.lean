/-
  LeanVM.Guest.B1.KeccakGkr.VkPStepsK

  Kernel-checked facts about `verify_keccak`'s twelve steps: their atoms, stores and values.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkPlace
import LeanVM.Guest.StmtsAppend

/-!
# The twelve steps' tables

`stB s`, `stTok s`, `stCur s`, `stCb s`, `stPn s`: step `s`'s first value, token, cursor, claim
and next claim values (`stepPs`). Checked by the kernel: no step statement is a pin, no step atom
is a store, every step atom needing a side condition is a load, each step's segment weights, flips
and `ι` term are atoms, and the values the steps pass on (`steps_idx`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr

@[expose] public section

namespace VkData

/-- Step `s`'s first value. -/
def stB (s : ℕ) : ℕ := (stepPs s).1
/-- Step `s`'s token. -/
def stTok (s : ℕ) : ℕ := (stepPs s).2.1
/-- Step `s`'s cursor. -/
def stCur (s : ℕ) : ℕ := (stepPs s).2.2.1
/-- Step `s`'s claim. -/
def stCb (s : ℕ) : ℕ := (stepPs s).2.2.2.1
/-- Step `s`'s next claim. -/
def stPn (s : ℕ) : ℕ := (stepPs s).2.2.2.2

/-- The value step `s` holds its next claim's pointer in. -/
def pnV (s : ℕ) : ℕ := stepTailB s + if s = 0 then 5 else 7

/-- Step `s`'s segment weights. -/
def segT (s b : ℕ) : List Stmt :=
  [.atom (.load (.n b) (.n 69) (22 * s + 2)), .atom (.mul (.n (b + 1)) (.n b) (.n 12))] ⧺
    eqfLevel0T (.n (b + 1)) 0 (b + 2)

/-- A load. -/
def isLoadB : Atom → Bool
  | .load .. => true
  | _ => false

theorem steps_noPin : vkStepsT.all (fun s ↦ !pinB s) = true := by decide +kernel

theorem steps_noStore : (atomsL vkStepsT).all (fun a ↦ !vkSt.contains a) = true := by
  decide +kernel

theorem steps_side : (atomsL vkStepsT).all (fun a ↦ !needsSide a || isLoadB a) = true := by
  decide +kernel

theorem steps_atoms : ∀ s < 12, ((segT s (stB s)).all isAtom && (flipsT s (stB s + 6)).all isAtom &&
    (iotaSegT s (stB s + 6) (flipsEnd s (stB s + 6)) (stB s + 4) (stB s + 5)).all isAtom) = true := by
  decide +kernel

/-- The values the steps pass on: the bounds the products need, each step's token and cursor
the previous call's returns, its claim and next claim the previous steps'. -/
theorem steps_idx : ∀ s < 12, 151 ≤ stB s ∧ stB s + 6 ≤ stepTailB s ∧ stCb s < stepTailB s ∧
    stPn s < stepTailB s ∧
    (s < 11 → stTok (s + 1) = curRets.getD s 0 - 1 ∧ stCur (s + 1) = curRets.getD s 0 ∧
      stPn (s + 1) = pnV s ∧ stCb (s + 1) = if s = 0 then 69 else pnV (s - 1)) ∧
    ¬(15 ≤ curRets.getD s 0 - 1 ∧ curRets.getD s 0 - 1 < 20) ∧
    curRets.getD s 0 - 1 ∉ [54, 63, 69, 73, 144, 636, 645, 646, 688, 689, 929] ∧
    curRets.getD s 0 - 1 ∉ curRets := by
  decide +kernel

end VkData

end
end LeanVM.Guest.B1.VerifySub
