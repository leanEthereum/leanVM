/-
  LeanVM.Guest.B1.Bits.GrindFwd

  `grind_check` inlined, on a caller's evaluated valuation: its own values are the honest ones.
-/

module

public import LeanVM.Guest.B1.Bits.Grind
public import LeanVM.Guest.B1.Fwd.Eval
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Bits.GrindData
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# `grind_check` inlined, evaluated

A caller's completeness evaluates its body (`Fwd.ev`) from an oracle `wo` for the hints. On the
statements of `gcInlineT b o w tabs`, the caller's word `w` and tables `tabs` older than the
expansion (`w.idx < o`, `tabs.idx < o`), no store into its values (`loadInto`), the oracle at the
windows the honest ones (`gcWin`), a memory where the windows' range checks pass (`hrc`) and the
tables at `tabs` (`WinTabs`): every own value is `gcVals`', the range
checks' complements and touched words being the only ones their relations allow. So
`gcInline_complete_of` applies.

The proof is for `gcInlineOT b o off w tabs`, the expansion with its table reads at `off`, where
the tables are a constant `tabs·g^off` folded into the reads; `gcInlineT` is it at `off = 0`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- A load into one of the values `lo ..< hi`. -/
def loadInto (lo hi : ℕ) : Atom → Bool
  | .load d _ _ => decide (lo ≤ d.idx ∧ d.idx < hi)
  | _ => false

theorem rdAt_of_loadHolds {rd : Reader} {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) :
    rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

/-- The honest window `j ≤ gcW b` of the word `w` (`gcVals`' value `2 + j`, which reads neither the
memory nor the tables). -/
noncomputable def gcWin (b : ℕ) (w : E) (j : ℕ) : E := gcVals (fun _ => none) b w 0 (2 + j)

theorem gcVals_win {rd : Reader} {b : ℕ} {w tabs : E} {j : ℕ} (hj : j ≤ gcW b) :
    gcVals rd b w tabs (2 + j) = gcWin b w j := by
  unfold gcWin gcVals
  simp only [show ¬ (2 + j = 0) by omega, show ¬ (2 + j = 1) by omega, ↓reduceIte]
  by_cases h : 2 + j < gcW b + 2
  · simp only [h, ↓reduceIte]
  · simp only [show 2 + j = gcW b + 2 by omega, ↓reduceIte]

/-! ## `grind_check` inlined on constant tables -/

/-- `gcHead b`, its table read at `off`. -/
def gcHeadO (b off : ℕ) : List Stmt :=
  [.atom (.hint (.windowsExp (.n 0) b 11 (gcW b)
      (.stack ((List.range (gcW b)).map fun j => .n (2 + j))))),
    .atom (.hint (.windowsExp (.n 0) (b + 11 * gcW b) (gcTop b) 1 (.stack [.n (gcW b + 2)]))),
    .atom (.const (.n (gcW b + 3)) (wBound (gcTop b))),
    .atom (.rangeCheck (.n (gcW b + 2)) (.n (gcW b + 4)) (.n (gcW b + 5)) (.n (gcW b + 6))
      (.n (gcW b + 3))),
    .atom (.mul (.n (gcW b + 7)) (.n 1) (.n (gcW b + 2))),
    .atom (.load (.n (gcW b + 8)) (.n (gcW b + 7)) off)]

/-- `gcIterAt W i`, its table read at `off`. -/
def gcIterAtO (W i off : ℕ) : List Stmt :=
  [.atom (.const (.n (W + 9 * i)) (wBound 11)),
    .atom (.rangeCheck (.n (W + 2 - i)) (.n (W + 9 * i + 1)) (.n (W + 9 * i + 2))
      (.n (W + 9 * i + 3)) (.n (W + 9 * i))),
    .atom (.const (.n (W + 9 * i + 4)) (word 2048 0)),
    .atom (.mul (.n (W + 9 * i + 5)) (.n (W + 9 * i - 1)) (.n (W + 9 * i + 4))),
    .atom (.mul (.n (W + 9 * i + 6)) (.n 1) (.n (W + 2 - i))),
    .atom (.load (.n (W + 9 * i + 7)) (.n (W + 9 * i + 6)) off),
    .atom (.add (.n (W + 9 * i + 8)) (.n (W + 9 * i + 5)) (.n (W + 9 * i + 7)))]

/-- `gcPre b`, its table reads at `off`. -/
def gcPreO (b off : ℕ) : List Stmt :=
  gcHeadO b off ⧺ ((List.range (gcW b)).map fun i => gcIterAtO (gcW b) (i + 1) off).flatten ⧺
    gcTailPre b

/-- **`grind_check(w, t·g^off, b)` inlined**, its own values from `.n o`, its table reads at `off`. -/
def gcInlineOT (b o off : ℕ) (w tabs : V) : List Stmt := Stmt.renameList (gcRen o w tabs) (gcPreO b off)

theorem winTab_loadO {rd : Reader} {t : E} {off : ℕ} (ht : WinTabs rd (t * gen ^ off)) {e : ℕ}
    (he : e < 2 ^ 11) : LoadHolds rd (t * gen ^ e) off (eOfNat e) := by
  have h := winTab_load ht he
  rw [mul_right_comm, loadHolds_mul_gen_pow, Nat.add_zero] at h
  exact h

variable {rd : Reader} {S : List Atom} {wo : ℕ → E} {σ : Val}

end
end LeanVM.Guest.B1
