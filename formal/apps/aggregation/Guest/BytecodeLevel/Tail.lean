/-
  Guest.BytecodeLevel.Tail

  How a compiled function's body ends: its return, and a loop helper's tail call.
-/

module

public import Guest.Check

/-!
# A body's end

`lastOkC`: no statement of a body returns but the last, a `ret`. `tailArgs`: a loop helper's tail
call's arguments (`tailArgsL` without the walk of the body `lastOkC` makes needless), and
`nextCells` the next frame's cells the compiler computes them in. The
completeness, sharing and frame checks read them; this module imports none of the guest's data
(`Guest/ViewFirewall.lean`).
-/

namespace LeanVM.Guest.BytecodeLevel

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check

@[expose] public section

/-- A body's statements: none returns but the last, a `ret`. -/
def lastOkC : List Core.Stmt → Bool
  | [] => false
  | [.ret _] => true
  | s :: ss => Stmt.noRet s && lastOkC ss

/-- A loop helper's tail call's arguments: its body `pre ++ [callIf c f args, ret []]`, `f` the
function itself and `pre` without `ret`; else `[]`. -/
def tailArgs (fn : Core.Fn) : List V :=
  match fn.body.reverse with
  | .ret [] :: .callIf _ g args :: rpre => bif g == fn.id && Stmt.noRetList rpre.reverse then args else []
  | _ => []

/-- `tailArgs` read off the last two statements: equal to it on a body `lastOkC` accepts
(`tailArgs_of_lastOkC`), without the walk of the statements before. -/
def tailArgsL (fn : Core.Fn) : List V :=
  match fn.body.reverse with
  | .ret [] :: .callIf _ g args :: _ => bif g == fn.id then args else []
  | _ => []

/-- The next frame's parameter cells `n + 2 + k` the tail call's arguments `k` (of `ta`) have in the
certificate's cells `locs`, where the compiler computes them. -/
def nextCells (locs : List ℕ) (n : ℕ) (ta : List V) : List ℕ :=
  ta.zipIdx.filterMap fun p ↦ bif Nat.beq (locs.getD p.1.idx 0) (n + (2 + p.2)) then some (n + (2 + p.2)) else none

end
end LeanVM.Guest.BytecodeLevel
