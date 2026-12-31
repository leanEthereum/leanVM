import LeanVM.Compiler.Check.Complete.Check

/-!
# Accepted and rejected dispatches

Small dispatches, one thing wrong in each rejected one, evaluated by the kernel.
-/

namespace LeanVMTests.Compiler.Check.Dispatch

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckC

namespace Small

/-- The values `0` (the selector), `1` (an argument) and `2` (a returned word), at `3`, `4` and the return cell `5`. -/
noncomputable def P : PlaceTable := .ofRow 1 ([3, 4, 5].map fun c => packLoc (some (.cell c)))

/-- The dispatch of function `9`, `v2 = match v0 { fs[j](v1) }`, placed as `p` in a frame of `10` cells: the header, the
frame's own frame pointer (cell `2`), the selector, the argument and the `1` (cell `6`) written, the selector and the
argument known. `D` says what the cells `2` and `6` hold. -/
noncomputable def ck (sh : List (List FnId × Nat)) (fs : List FnId) (p : PStmt)
    (D : List (Nat × Def) := [(2, .selfFp), (6, .const 1 0 0)]) : Bool :=
  (ckDisp ⟨[], 0, 0⟩ fs [⟨[], 0, 1⟩] [⟨[], 0, 2⟩]
    ⟨P, ⟨.leaf 0, .leaf 0⟩, 10, 9, false, sh, [], []⟩ [] ⟨95 <<< 64, 92 <<< 64, 3 <<< 64, 0, D⟩ [p]).isSome

abbrev sh : List (List FnId × Nat) := [([5, 6], 40), ([5, 6, 7], 42)]

-- accepted: the second table, a callee twice, the first table
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [4] [5]) = true := by decide +kernel
example : ck [([5, 5], 40)] [5, 5] (.dispatch [] [5, 5] 7 8 3 9 6 40 [4] [5]) = true := by decide +kernel
example : ck sh [5, 6] (.dispatch [] [5, 6] 7 8 3 9 6 40 [4] [5]) = true := by decide +kernel
-- the table: another first slot, the first slot of another table, a table not given
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 43 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 40 [4] [5]) = false := by decide +kernel
example : ck [] [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [4] [5]) = false := by decide +kernel
-- the callees: the core's in another order, the placed ones in another order, fewer than the table's, more, itself
example : ck sh [6, 5, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [6, 5, 7] 7 8 3 9 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6] (.dispatch [] [5, 6] 7 8 3 9 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7, 8] (.dispatch [] [5, 6, 7, 8] 7 8 3 9 6 42 [4] [5]) = false := by decide +kernel
example : ck [([5, 9], 40)] [5, 9] (.dispatch [] [5, 9] 7 8 3 9 6 40 [4] [5]) = false := by decide +kernel
-- the cells: the selector's, the argument's, the returned word's, no argument, the `1`
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 4 9 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [3] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [4] [4]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 4 42 [4] [5]) = false := by decide +kernel
-- the cell `2` holds nothing known, or the constant `1`: not the frame's own frame pointer
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [4] [5]) [(6, .const 1 0 0)] = false := by
  decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 9 6 42 [4] [5]) [(2, .const 1 0 0), (6, .const 1 0 0)] =
    false := by decide +kernel
-- the frame pointer, the join and the entry: one cell for two of them, a cell already written, a cell past the frame
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 7 3 9 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 7 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 8 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 4 8 3 9 6 42 [4] [5]) = false := by decide +kernel
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 10 6 42 [4] [5]) = false := by decide +kernel
-- the returned word's cell taken by the entry
example : ck sh [5, 6, 7] (.dispatch [] [5, 6, 7] 7 8 3 5 6 42 [4] [5]) = false := by decide +kernel

end Small

end LeanVMTests.Compiler.Check.Dispatch
