import LeanVM.Compiler.Check.Complete.Check

/-!
# Accepted and rejected dispatches

Small dispatches, one thing wrong in each rejected one, evaluated by the kernel.
-/

namespace LeanVMTests.Compiler.Check.Dispatch

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckC

namespace Small

/-- The values `0` (the selector), `1` (an argument) and `2` (a returned word), at `2`, `3` and the return cell `4`. -/
noncomputable def P : PlaceTable := .ofRow 1 ([2, 3, 4].map fun c => packLoc (some (.cell c)))

/-- The dispatch of function `9`, `v2 = match v0 { fs[j](v1) }`, placed as `p` in a frame of `10` cells: the header, the
selector, the argument, the frame's own pointer (cell `5`) and the `1` (cell `6`) written, the selector and the argument
known. -/
noncomputable def ck (sh : List (List FnId × Nat)) (fs : List FnId) (p : PStmt) : Bool :=
  (ckDisp ⟨[], 0, 0⟩ fs [⟨[], 0, 1⟩] [⟨[], 0, 2⟩]
    ⟨P, ⟨.leaf 0, .leaf 0⟩, 10, 9, 2, 1, fun _ => false, sh, [], []⟩ []
    ⟨111 <<< 64, 108 <<< 64, 3 <<< 64, 0, [(5, .selfFp), (6, .const 1 0 0)]⟩ [p]).isSome

abbrev sh : List (List FnId × Nat) := [([5, 6], 40), ([5, 6, 7], 42)]

-- accepted: the second table, a callee twice, the first table
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 42 [3] [4]) = true := by decide +kernel
example : ck [([5, 5], 40)] [5, 5] (.dispatch [] [5, 5] 7 8 2 9 6 5 40 [3] [4]) = true := by decide +kernel
example : ck sh [5, 6] (.dispatch [] [5, 6] 7 8 2 9 6 5 40 [3] [4]) = true := by decide +kernel
-- the table: another first slot, the first slot of another table, a table not given
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 43 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 40 [3] [4]) = false := by decide +kernel
example : ck [] [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 42 [3] [4]) = false := by decide +kernel
-- the callees: the core's in another order, the placed ones in another order, fewer than the table's, more, itself
example : ck sh [6, 5, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [6, 5, 7] 7 8 2 9 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6] (.dispatch [] [5, 6] 7 8 2 9 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7, 8] (.dispatch [] [5, 6, 7, 8] 7 8 2 9 6 5 42 [3] [4]) = false := by decide +kernel
example : ck [([5, 9], 40)] [5, 9] (.dispatch [] [5, 9] 7 8 2 9 6 5 40 [3] [4]) = false := by decide +kernel
-- the cells: the selector's, the argument's, the returned word's, the `1`, the frame's own pointer
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 42 [2] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 42 [3] [3]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 5 42 [] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 3 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 6 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 9 6 3 42 [3] [4]) = false := by decide +kernel
-- the frame pointer, the join and the entry: one cell for two of them, a cell already written, a cell past the frame
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 7 2 9 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 7 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 8 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 3 8 2 9 6 5 42 [3] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 10 6 5 42 [3] [4]) = false := by decide +kernel
-- the returned word's cell taken by the entry
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 2 4 6 5 42 [3] [4]) = false := by decide +kernel

end Small

end LeanVMTests.Compiler.Check.Dispatch
