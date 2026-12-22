import LeanVMTests.Compiler.Check.Functions

/-!
# The check cut at each statement

A function's walk is cut after its first `n` statements: `ckL` on them, then on the others from the state and the placed
statements it gives. Every cut gives the verdict of the whole walk, or its first piece is refused.
-/

set_option maxRecDepth 20000

namespace LeanVMTests.Compiler.Check.Pieces

open LeanVM LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Semantics LeanVM.Compiler.CheckC
open Functions (n one self1 self2 ret add mul rt xo mu br own table)

/-- The walks of function `9`, cut after `0`, `1`, … statements: whether each returns, `none` for a cut whose first
piece is refused or returns. -/
noncomputable def cuts (l : List (Nat × Loc)) (body : List Stmt) (pb : List PStmt) : List (Option Bool) :=
  let ps := one :: self1 :: self2 :: pb
  let e := envOf { P := table (l ++ Functions.base), tb := own (blockOps ps 0) } ⟨9, [n 2, n 3], body⟩ ⟨9, ps, 40⟩
  match initC e [n 2, n 3] header with
  | none => []
  | some st => (List.range (body.length + 1)).map fun i =>
      match ckL e (body.take i) st ps with
      | some (.fall st1 ps1) => some (retB (ckL e (body.drop i) st1 ps1))
      | _ => none

example : cuts [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 4, ret] =
    [some true, some true, some true, none] := by decide +kernel
/-- The second instruction has another operand: refused in the piece that has it. -/
example : cuts [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 3 4, ret] =
    [some false, some false, none, none] := by decide +kernel
/-- A branch before the cut and after it. -/
example : cuts [(11, .cell 20)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 2 3, rt]
    [br [xo 2 3 20] [mu 2 3 20], mu 2 3 4, ret] = [some true, some true, some true, none] := by decide +kernel

end LeanVMTests.Compiler.Check.Pieces
