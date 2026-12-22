import LeanVM.Compiler.Check.Complete.Check

/-!
# Accepted and rejected dispatches

Small dispatches, one thing wrong in each rejected one, evaluated by the kernel.
-/

namespace LeanVMTests.Compiler.Check.Dispatch

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckC

namespace Small

/-- The values `0` (the selector), `1` (an argument) and `2` (a returned word), at `2`, `3` and the return cell `4`. -/
def P : V → Option Loc
  | ⟨[], 0, 0⟩ => some (.cell 2)
  | ⟨[], 0, 1⟩ => some (.cell 3)
  | ⟨[], 0, 2⟩ => some (.cell 4)
  | _ => none

/-- The dispatch of function `9`, `v2 = match v0 { fs[j](v1) }`, placed as `p` in a frame of `9` cells: the header, the
selector, the argument and the `1` (cell `5`) written, the selector and the argument known. -/
def ck (sh : List (List FnId × Nat)) (fs : List FnId) (p : PStmt) : Bool :=
  (ckDisp ⟨[], 0, 0⟩ fs [⟨[], 0, 1⟩] [⟨[], 0, 2⟩] ⟨P, 9, 9, 2, fun _ => false, sh, []⟩
    (CSt.df { W := 47, L := 44, K := 3, D := {} } 5 (.const 1 0 0)) [p]).isSome

abbrev sh : List (List FnId × Nat) := [([5, 6], 40), ([5, 6, 7], 42)]

-- accepted: the second table, a callee twice, the first table
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 42 [3] [4]) = true := by decide +kernel
example : ck [([5, 5], 40)] [5, 5] (.dispatch [] [5, 5] 6 7 2 8 5 40 [3] [4]) = true := by decide +kernel
example : ck sh [5, 6] (.dispatch [] [5, 6] 6 7 2 8 5 40 [3] [4]) = true := by decide +kernel
-- the table: another first slot, the first slot of another table, a table not given
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 43 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 40 [3] [4]) = false := by decide +kernel
example : ck [] [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 42 [3] [4]) = false := by decide +kernel
-- the callees: the core's in another order, the placed ones in another order, fewer than the table's, more, itself
example : ck sh [6, 5, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [6, 5, 7] 6 7 2 8 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6] (.dispatch [] [5, 6] 6 7 2 8 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7, 8] (.dispatch [] [5, 6, 7, 8] 6 7 2 8 5 42 [3] [4]) = false := by decide +kernel
example : ck [([5, 9], 40)] [5, 9] (.dispatch [] [5, 9] 6 7 2 8 5 40 [3] [4]) = false := by decide +kernel
-- the cells: the selector's, the argument's, the returned word's, the `1`
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 3 8 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 42 [2] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 42 [3] [3]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 5 42 [] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 8 3 42 [3] [4]) = false := by decide +kernel
-- the frame pointer, the join and the entry: one cell for two of them, a cell already written, a cell past the frame
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 6 2 8 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 7 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 3 7 2 8 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 9 5 42 [3] [4]) = false := by decide +kernel
-- the returned word's cell taken by the entry
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 6 7 2 4 5 42 [3] [4]) = false := by decide +kernel

end Small

end LeanVMTests.Compiler.Check.Dispatch
