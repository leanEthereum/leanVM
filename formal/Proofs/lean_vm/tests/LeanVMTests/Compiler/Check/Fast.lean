import LeanVM.Compiler.Check.Complete.Fast.FinalF
import LeanVMTests.Compiler.Check.Functions

/-!
# Functions the fast check accepts and refuses

The functions of `Functions.lean`, by `Fast.checkF`. Each line is one verdict with three tables of defining
instructions: the function's own, an empty one and a false one. The table changes no verdict here; that a wrong one
makes
the check accept nothing `checkC` refuses is `checkC_of_checkF`.
-/

set_option maxRecDepth 20000

namespace LeanVMTests.Compiler.Check.Fast

open LeanVM LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Semantics LeanVM.Compiler.CheckC
open LeanVM.Compiler.CheckC.Fast (Tabs checkF checkC_of_checkF)
open Functions (n one self1 self2 ret base places add mul eq const load rt xo mu st ld br mat30 run lr)

/-! ## The tables -/

/-- The cell an instruction defines, and its entry. The one constant of several limbs is number `0`. -/
def entry : LOp → List (Nat × Nat)
  | .set c (.const x 0 0) => [(c, 8 * x + 1)]
  | .set c (.const _ _ _) => [(c, 5)]
  | .mul a b c => [(c, 8 * (a + 2 ^ 20 * b))]
  | .xor a b c => [(c, 8 * (a + 2 ^ 20 * b) + 2)]
  | .deref q _ _ .fp => [(q + 1, 3)]
  | .deref p o c .cell => [(c, 8 * (p + 2 ^ 20 * o) + 4)]
  | _ => []

/-- The constant of several limbs. -/
def wide : LOp → Nat
  | .set _ (.const _ 0 0) => 0
  | .set _ (.const x y z) => x + 2 ^ 64 * y + 2 ^ 128 * z
  | _ => 0

/-- The entry of the first instruction that defines the cell `c`. -/
def look (c : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d, x) :: l => bif Nat.beq c d then x else look c l

/-- The table of the instructions `ops`. -/
def own (ops : List LOp) : Tabs :=
  let es := ops.flatMap entry
  ⟨.leaf ((List.range 64).foldl (fun a c => a + 2 ^ (68 * c) * look c es) 0), .leaf ((ops.map wide).foldl max 0)⟩

/-- Every cell holds the constant `1`. -/
def wrong : Tabs := ⟨.leaf ((List.range 64).foldl (fun a c => a + 2 ^ (68 * c) * 9) 0), .leaf 0⟩

/-! ## The check -/

/-- The table of `places l`. -/
noncomputable def table (l : List (Nat × Loc)) : PlaceTable :=
  .ofRow 1 ((List.range 40).map fun i => packLoc (places l (n i)))

/-- The verdict on function `9`, as `Functions.ck` has it, with the table `tb`. -/
noncomputable def ckT (tb : Tabs) (l : List (Nat × Loc)) (body : List Stmt) (pb : List PStmt) (size : Nat) : Bool :=
  checkF { P := table (l ++ base), tb } ⟨9, [n 2, n 3], body⟩ ⟨9, one :: self1 :: self2 :: pb, size⟩

/-- The verdict is `r` with each table. -/
noncomputable def ck (r : Bool) (l : List (Nat × Loc)) (body : List Stmt) (pb : List PStmt) (size : Nat := 40) : Bool :=
  [own (blockOps (one :: self1 :: self2 :: pb) 0), ⟨.leaf 0, .leaf 0⟩, wrong].all fun tb => ckT tb l body pb size == r

/-! ## One writer, and the write before the read -/

example : ck true [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 4, ret] = true := by decide +kernel
/-- Two values in one cell. -/
example : ck false [(11, .cell 20)] [add 10 2 3, mul 11 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 2 3 20, mu 20 2 4, ret] =
    true := by decide +kernel
/-- The two instructions exchanged; the first missing. -/
example : ck false [] [add 10 2 3, mul 9 10 2, rt] [mu 20 2 4, xo 2 3 20, ret] = true := by decide +kernel
example : ck false [] [add 10 2 3, mul 9 10 2, rt] [mu 20 2 4, ret] = true := by decide +kernel
/-- A value over a parameter, over the header, past the frame. -/
example : ck false [(10, .cell 2)] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 2, mu 2 2 4, ret] = true := by decide +kernel
example : ck false [(10, .cell 1)] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 1, mu 1 2 4, ret] = true := by decide +kernel
example : ck false [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 4, ret] 20 = true := by decide +kernel
/-- Another operand; another operation; an instruction no atom asks for; no return. -/
example : ck false [] [add 10 2 3, mul 9 10 2, rt] [xo 2 2 20, mu 20 2 4, ret] = true := by decide +kernel
example : ck false [] [add 10 2 3, mul 9 10 2, rt] [mu 2 3 20, mu 20 2 4, ret] = true := by decide +kernel
example : ck false [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 4, xo 2 3 4, ret] = true := by decide +kernel
example : ck false [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 4] = true := by decide +kernel
/-- The value returned is not in the return cell. -/
example : ck false [(9, .cell 24)] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 24, ret] = true := by decide +kernel

/-! ## Constants -/

example : ck true [] [const 10 (word 5 0 0), mul 9 10 2, rt] [st 20 5, mu 20 2 4, ret] = true := by decide +kernel
example : ck false [] [const 10 (word 5 0 0), mul 9 10 2, rt] [st 20 6, mu 20 2 4, ret] = true := by decide +kernel
/-- Of several limbs; a limb is wrong. -/
example : ck true [] [const 10 (word 5 0 1), mul 9 10 2, rt] [Functions.op (.set 20 (.const 5 0 1)), mu 20 2 4, ret] =
    true := by decide +kernel
example : ck false [] [const 10 (word 5 0 1), mul 9 10 2, rt] [Functions.op (.set 20 (.const 5 1 0)), mu 20 2 4, ret] =
    true := by decide +kernel
/-- One cell for two equal constants; for two different ones. -/
example : ck true [(11, .cell 20)] [const 10 (word 5 0 0), const 11 (word 5 0 0), mul 9 10 11, rt]
    [st 20 5, mu 20 20 4, ret] = true := by decide +kernel
example : ck false [(11, .cell 20)] [const 10 (word 5 0 0), const 11 (word 6 0 0), mul 9 10 11, rt]
    [st 20 5, mu 20 20 4, ret] = true := by decide +kernel

/-! ## Joined values and branches -/

example : ck true [(11, .cell 20)] [add 10 2 3, mul 11 2 3, eq 10 11, mul 9 10 2, rt]
    [xo 2 3 20, mu 2 3 20, mu 20 2 4, ret] = true := by decide +kernel
/-- The equality is of other values. -/
example : ck false [(11, .cell 20)] [add 10 2 3, mul 11 2 3, eq 10 2, mul 9 10 2, rt]
    [xo 2 3 20, mu 2 3 20, mu 20 5 2, mu 20 2 4, ret] = true := by decide +kernel
example : ck true [(11, .cell 20)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 2 3, rt]
    [br [xo 2 3 20] [mu 2 3 20], mu 2 3 4, ret] = true := by decide +kernel
/-- A cell written in one arm, then again after the join; the same if that arm returns. -/
example : ck false [(12, .cell 20)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 2 3 20] [mu 2 3 21], mu 2 2 20, mu 2 3 4, ret] = true := by decide +kernel
example : ck true [(12, .cell 20)] [.ite (n 2) [add 10 2 3, mul 9 10 2, rt] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 2 3 20, mu 20 2 4, ret] [mu 2 3 21], mu 2 2 20, mu 2 3 4, ret] = true := by decide +kernel
/-- A cell written in one arm only, then read; the arms exchanged. -/
example : ck false [] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 10 3, rt]
    [br [xo 2 3 20] [mu 2 3 21], mu 20 3 4, ret] = true := by decide +kernel
example : ck false [] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 2 3, rt]
    [br [mu 2 3 21] [xo 2 3 20], mu 2 3 4, ret] = true := by decide +kernel

/-! ## Loads, shifted places, calls -/

example : ck true [(11, .cell 20)] [load 10 2 3, load 11 2 3, mul 9 10 11, rt] [ld 2 3 20, mu 20 20 4, ret] = true := by
  decide +kernel
/-- One cell for two loads of two addresses; the wrong offset; the wrong pointer. -/
example : ck false [(11, .cell 20)] [load 10 2 3, load 11 2 4, mul 9 10 11, rt] [ld 2 3 20, mu 20 20 4,
    ret] = true := by
  decide +kernel
example : ck false [] [load 10 2 3, mul 9 10 2, rt] [ld 2 4 20, mu 20 2 4, ret] = true := by decide +kernel
example : ck false [] [load 10 2 3, mul 9 10 2, rt] [ld 3 3 20, mu 20 2 4, ret] = true := by decide +kernel

/-- `Functions.fa`: a load at `1` past the pointer `30` of a frame run. -/
noncomputable def fa (r : Bool) (p : Loc) (off : Nat) : Bool :=
  ck r ((30, p) :: lr) [add 10 2 3, .atom (.frameAddr (n 30) run), load 12 30 1, mul 9 12 2, rt]
    [xo 2 3 20, ld 7 off 22, mu 22 2 4, ret]

example : fa true (.shifted 7 30) 31 = true := by decide +kernel
example : fa false (.shifted 7 30) 1 = true := by decide +kernel
example : fa false (.shifted 7 29) 30 = true := by decide +kernel
example : fa false (.shifted 5 30) 31 = true := by decide +kernel

/-- `Functions.call`: a shifted argument of a call. -/
noncomputable def call (r : Bool) (x : Nat) : Bool :=
  ck r ((30, .shifted 7 30) :: lr) [.atom (.frameAddr (n 30) run), .call 11 [n 30, n 2] [n 10], mul 9 10 2, rt]
    (mat30 (2 ^ 30) ++ [.call [] ⟨11, 26, 27, 5, [x, 2], [20], none, false⟩, mu 20 2 4, ret])

example : call true 24 = true := by decide +kernel
example : call false 7 = true := by decide +kernel

/-! ## The check it stands for -/

/-- `checkC` accepts, by the fast check with a false table. -/
example : checkC ⟨(table base).places, fun _ => false, [], []⟩ ⟨9, [n 2, n 3], [add 10 2 3, mul 9 10 2, rt]⟩
    ⟨9, [one, self1, self2, xo 2 3 20, mu 20 2 4, ret], 40⟩ = true :=
  checkC_of_checkF (G := { P := table base, tb := wrong }) (by decide +kernel)

end LeanVMTests.Compiler.Check.Fast
