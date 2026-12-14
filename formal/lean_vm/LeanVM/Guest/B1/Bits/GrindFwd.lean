/-
  LeanVM.Guest.B1.Bits.GrindFwd

  `grind_check` inlined with its table reads at an offset, and its honest windows.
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
# `grind_check` inlined, its table reads at an offset

`gcHeadO`, `gcIterAtO` and `gcPreO`: `gcHead`, `gcIterAt` and `gcPre` with their table reads at
`off`, the tables a constant `tabs·g^off` folded into the reads; `gcWin b w j`: the honest window `j`
of the word `w`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

/-- The honest window `j ≤ gcW b` of the word `w` (`gcVals`' value `2 + j`, which reads neither the
memory nor the tables). -/
noncomputable def gcWin (b : ℕ) (w : E) (j : ℕ) : E := gcVals (fun _ => none) b w 0 (2 + j)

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

variable {rd : Reader} {S : List Atom} {wo : ℕ → E} {σ : Val}

end
end LeanVM.Guest.B1
