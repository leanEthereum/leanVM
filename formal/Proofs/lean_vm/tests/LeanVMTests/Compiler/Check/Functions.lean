import LeanVM.Compiler.Check.Complete.Check
import LeanVM.Core.Word

/-!
# Functions `checkC` accepts and refuses

Every line is evaluated by the kernel. Each group has a function accepted, then the same with one thing wrong. A verdict
is given with three tables of instructions, the function's own, an empty one and a false one, and is `none` if they
differ. "The table read" has a function whose verdict the table changes.

Function `9` has the parameters `2` and `3`, in the cells `3` and `4`, and returns one word, in the cell `5`. The cell
`2` holds the frame's own frame pointer, the cell `6` holds `1`.
-/

set_option maxRecDepth 20000

namespace LeanVMTests.Compiler.Check.Functions

open LeanVM LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Semantics LeanVM.Compiler.CheckC

def n (i : Nat) : V := ⟨[], 0, i⟩
def op (o : LOp) : PStmt := .op [] o
def one : PStmt := op (.set 6 (.const 1 0 0))
def ret : PStmt := .ret [] 6

/-! ## The tables -/

def places (l : List (Nat × Loc)) (v : V) : Option Loc :=
  match l with
  | [] => none
  | (i, c) :: l => bif Nat.beq v.idx i then some c else places l v

/-- The table of `places l`. -/
noncomputable def table (l : List (Nat × Loc)) : PlaceTable :=
  .ofRow 1 ((List.range 64).map fun i => packLoc (places l (n i)))

/-- The cell an instruction defines, and its code. The one constant of several limbs is number `0`. -/
def entry : LOp → List (Nat × Nat)
  | .set c (.const x 0 0) => [(c, 8 * x + 1)]
  | .set c (.const _ _ _) => [(c, 5)]
  | .mul a b c => [(c, enc 0 a b)]
  | .xor a b c => [(c, enc 2 a b)]
  | .deref p o c => [(c, enc 4 p o)]
  | _ => []

/-- The constant of several limbs. -/
def wide : LOp → Nat
  | .set _ (.const _ 0 0) => 0
  | .set _ (.const x y z) => x + 2 ^ 64 * y + 2 ^ 128 * z
  | _ => 0

/-- The codes `f` of the first 64 cells, packed. -/
def codes (f : Nat → Nat) : T := .leaf ((List.range 64).foldl (fun a c => a + 2 ^ (68 * c) * f c) 0)

/-- The table of the instructions `ops`, the first that defines a cell, and of the frame's own frame pointer. -/
def own (ops : List LOp) : Tabs :=
  let es := (2, 3) :: ops.flatMap entry
  ⟨codes fun c => (es.lookup c).getD 0, .leaf ((ops.map wide).foldl max 0)⟩

def empty : Tabs := ⟨.leaf 0, .leaf 0⟩

/-- Every cell holds the constant `1`. -/
def wrong : Tabs := ⟨codes fun _ => 9, .leaf 0⟩

/-- The verdict on function `9`, of parameters `2` and `3`, with the table `tb`. -/
noncomputable def verdictBy (l : List (Nat × Loc)) (body : List Stmt) (pb : List PStmt) (size : Nat) (tb : Tabs) :
    Bool := checkC { P := table l, tb } ⟨9, [n 2, n 3], body⟩ ⟨9, pb, size⟩

/-- The verdict if it is the same with each table. -/
noncomputable def verdict (l : List (Nat × Loc)) (body : List Stmt) (pb : List PStmt) (size : Nat) : Option Bool :=
  let r := verdictBy l body pb size
  bif r (own (blockOps pb 0)) == r empty && r empty == r wrong then some (r empty) else none

/-! ## The functions -/

/-- The parameters and `r = 9` in the return cell; `10`, `11`, … in the cells `20`, `21`, … -/
def base : List (Nat × Loc) :=
  [(2, .cell 3), (3, .cell 4), (9, .cell 5), (10, .cell 20), (11, .cell 21), (12, .cell 22), (13, .cell 23),
    (30, .cell 30), (31, .cell 31)]

/-- `l` before the usual places. -/
noncomputable def ck (l : List (Nat × Loc)) (body : List Stmt) (pb : List PStmt) (size : Nat := 40) : Option Bool :=
  verdict (l ++ base) body (one :: pb) size

def add (d a b : Nat) : Stmt := .atom (.add (n d) (n a) (n b))
def mul (d a b : Nat) : Stmt := .atom (.mul (n d) (n a) (n b))
def eq (a b : Nat) : Stmt := .atom (.assertEq (n a) (n b))
def const (d : Nat) (c : Parameters.E) : Stmt := .atom (.const (n d) c)
def load (d p off : Nat) : Stmt := .atom (.load (n d) (n p) off)
def rt : Stmt := .ret [n 9]
def xo (a b c : Nat) : PStmt := op (.xor a b c)
def mu (a b c : Nat) : PStmt := op (.mul a b c)
def st (c x : Nat) : PStmt := op (.set c (.const x 0 0))
def ld (p off c : Nat) : PStmt := op (.deref p off c)

/-! ## One writer, and the write before the read -/

example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 20, mu 20 3 5, ret] = some true := by decide +kernel
/-- Two values in one cell. -/
example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, mul 9 10 2, rt]
    [xo 3 4 20, mu 3 4 20, mu 20 3 5, ret] = some false := by
  decide +kernel
/-- The two instructions exchanged: `20` is read before it is written. -/
example : ck [] [add 10 2 3, mul 9 10 2, rt] [mu 20 3 5, xo 3 4 20, ret] = some false := by decide +kernel
/-- The cell `20` is never written. -/
example : ck [] [add 10 2 3, mul 9 10 2, rt] [mu 20 3 5, ret] = some false := by decide +kernel
/-- A value over a parameter. -/
example : ck [(10, .cell 3)] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 3, mu 3 3 5, ret] = some false := by decide +kernel
/-- A value over the frame's own frame pointer. -/
example : ck [(10, .cell 2)] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 2, mu 2 3 5, ret] = some false := by decide +kernel
/-- A value over the header, and past the frame. -/
example : ck [(10, .cell 1)] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 1, mu 1 3 5, ret] = some false := by decide +kernel
example : ck [(10, .cell 40)] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 40, mu 40 3 5, ret] = some false := by decide +kernel
/-- Another operand; another operation; an instruction no atom asks for, on written cells. -/
example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 3 3 20, mu 20 3 5, ret] = some false := by decide +kernel
example : ck [] [add 10 2 3, mul 9 10 2, rt] [mu 3 4 20, mu 20 3 5, ret] = some false := by decide +kernel
example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 20, mu 20 3 5, xo 3 4 5, ret] = some false := by decide +kernel
/-- A cell past the frame; no return. -/
example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 20, mu 20 3 5, ret] 20 = some false := by decide +kernel
example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 20, mu 20 3 5] = some false := by decide +kernel
/-- The value returned is in another cell than the return cell: this check asks that it is known, the soundness check
that it is in its cell. A value returned that no statement gives. -/
example : ck [(9, .cell 24)] [add 10 2 3, mul 9 10 2, rt] [xo 3 4 20, mu 20 3 24, ret] = some true := by decide +kernel
example : ck [] [add 10 2 3, mul 9 10 2, .ret [n 12]] [xo 3 4 20, mu 20 3 5, ret] = some false := by decide +kernel

/-! ## Constants -/

example : ck [] [const 10 (word 5 0 0), mul 9 10 2, rt] [st 20 5, mu 20 3 5, ret] = some true := by decide +kernel
/-- The wrong constant. -/
example : ck [] [const 10 (word 5 0 0), mul 9 10 2, rt] [st 20 6, mu 20 3 5, ret] = some false := by decide +kernel
example : ck [] [const 10 (word 5 0 1), mul 9 10 2, rt] [st 20 5, mu 20 3 5, ret] = some false := by decide +kernel
/-- Of several limbs; two limbs exchanged. -/
example : ck [] [const 10 (word 5 0 1), mul 9 10 2, rt] [op (.set 20 (.const 5 0 1)), mu 20 3 5, ret] = some true := by
  decide +kernel
example : ck [] [const 10 (word 5 0 1), mul 9 10 2, rt] [op (.set 20 (.const 5 1 0)), mu 20 3 5, ret] = some false := by
  decide +kernel
/-- One cell for two equal constants; for two different ones. -/
example : ck [(11, .cell 20)] [const 10 (word 5 0 0), const 11 (word 5 0 0), mul 9 10 11, rt]
    [st 20 5, mu 20 20 5, ret] = some true := by decide +kernel
example : ck [(11, .cell 20)] [const 10 (word 5 0 0), const 11 (word 6 0 0), mul 9 10 11, rt]
    [st 20 5, mu 20 20 5, ret] = some false := by decide +kernel

/-! ## Joined values: a cell written twice, the second time an assertion -/

example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, eq 10 11, mul 9 10 2, rt]
    [xo 3 4 20, mu 3 4 20, mu 20 3 5, ret] = some true := by decide +kernel
/-- With a branch before the values, which may return. -/
example : ck [(11, .cell 20)] [.ite (n 2) [mul 9 2 2, rt] [], add 10 2 3, mul 11 2 3, eq 10 11, mul 9 10 2, rt]
    [.ite [] 3 25 [mu 3 3 5, ret] false 0 0 [], xo 3 4 20, mu 3 4 20, mu 20 3 5, ret] = some true := by decide +kernel
/-- The equality is of other values; it comes after a branch that may return. -/
example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, eq 10 2, mul 9 10 2, rt]
    [xo 3 4 20, mu 3 4 20, mu 20 6 3, mu 20 3 5, ret] = some false := by decide +kernel
example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, .ite (n 2) [mul 9 2 2, rt] [], eq 10 11, mul 9 10 2, rt]
    [xo 3 4 20, mu 3 4 20, .ite [] 3 25 [mu 3 3 5, ret] false 0 0 [], mu 20 3 5, ret] = some false := by
  decide +kernel

/-! ## Branches

`if x == 0: a else: b`, then the rest. `10` is set by both arms. -/

def br (a b : List PStmt) : PStmt := .ite [] 3 25 a true 26 6 b

example : ck [(11, .cell 20)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 2 3, rt]
    [br [xo 3 4 20] [mu 3 4 20], mu 3 4 5, ret] = some true := by decide +kernel
/-- A cell written in one arm, then again after the join. -/
example : ck [(12, .cell 20)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 3 4 20] [mu 3 4 21], mu 3 3 20, mu 3 4 5, ret] = some false := by decide +kernel
example : ck [(12, .cell 21)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 3 4 20] [mu 3 4 21], mu 3 3 21, mu 3 4 5, ret] = some false := by decide +kernel
/-- The same if the arm that writes it returns. -/
example : ck [(12, .cell 20)] [.ite (n 2) [add 10 2 3, mul 9 10 2, rt] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 3 4 20, mu 20 3 5, ret] [mu 3 4 21], mu 3 3 20, mu 3 4 5, ret] = some true := by decide +kernel
/-- A cell written in one arm only, then read. -/
example : ck [] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 10 3, rt]
    [br [xo 3 4 20] [mu 3 4 21], mu 20 4 5, ret] = some false := by decide +kernel
/-- The two arms exchanged. -/
example : ck [] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 2 3, rt]
    [br [mu 3 4 21] [xo 3 4 20], mu 3 4 5, ret] = some false := by decide +kernel
/-- An `if` with nothing in either arm. -/
example : ck [] [.ite (n 2) [] [], mul 9 2 3, rt] [.ite [] 3 25 [] true 26 6 [], mu 3 4 5, ret] = some true := by
  decide +kernel
/-- The cell of the branch's target is a value's. -/
example : ck [] [add 10 2 3, .ite (n 2) [] [], mul 9 2 3, rt]
    [xo 3 4 20, .ite [] 3 20 [] true 26 6 [], mu 3 4 5, ret] = some false := by decide +kernel
/-- The branch is on another value. -/
example : ck [] [.ite (n 2) [] [], mul 9 2 3, rt] [.ite [] 4 25 [] true 26 6 [], mu 3 4 5, ret] = some false := by
  decide +kernel

/-- `main` with a branch on the constant `10`, placed as `pb`: its jumps take the frame pointer from the cell `2`. -/
noncomputable def mainBr (pb : List PStmt) : Bool :=
  checkC { P := table base, tb := empty } ⟨1, [], [const 10 (word 5 0 0), .ite (n 10) [] [], .ret []]⟩
    ⟨1, pb ++ [one, st 20 5, .ite [] 20 25 [] true 26 6 [], .halt [] 6 27], 40⟩

/-- `main` has set its own frame pointer, the constant `1`, in the cell `2`; it has not; it has set another constant. -/
example : mainBr [st 2 1] = true := by decide +kernel
example : mainBr [] = false := by decide +kernel
example : mainBr [st 2 2] = false := by decide +kernel

/-! ## Loads -/

example : ck [] [load 10 2 3, load 11 2 3, mul 9 10 2, rt] [ld 3 3 20, ld 3 3 21, mu 20 3 5, ret] = some true := by
  decide +kernel
/-- One cell for two loads of one address; of two addresses. -/
example : ck [(11, .cell 20)] [load 10 2 3, load 11 2 3, mul 9 10 11, rt] [ld 3 3 20, mu 20 20 5, ret] = some true := by
  decide +kernel
example : ck [(11, .cell 20)] [load 10 2 3, load 11 2 4, mul 9 10 11, rt]
    [ld 3 3 20, mu 20 20 5, ret] = some false := by decide +kernel
example : ck [(11, .cell 20)] [load 10 2 3, load 11 3 3, mul 9 10 11, rt]
    [ld 3 3 20, mu 20 20 5, ret] = some false := by decide +kernel
/-- The wrong offset, the wrong pointer. -/
example : ck [] [load 10 2 3, mul 9 10 2, rt] [ld 3 4 20, mu 20 3 5, ret] = some false := by decide +kernel
example : ck [] [load 10 2 3, mul 9 10 2, rt] [ld 4 3 20, mu 20 3 5, ret] = some false := by decide +kernel

/-! ## The table read

The cell `20` gets its word from a call. The load `11` asserts it, by an instruction on a written cell, which the walk
does not list, and the load `12` repeats `11` without an instruction: only the table says what the cell holds. -/

noncomputable def again (tb : Tabs) : Bool :=
  verdictBy ([(11, .cell 20), (12, .cell 20)] ++ base)
    [.call 11 [n 2] [n 10], load 11 2 3, load 12 2 3, eq 10 11, mul 9 10 12, rt]
    [one, .call [] ⟨11, 26, 27, 6, 28, [3], [20], none⟩, ld 3 3 20, mu 20 20 5, ret] 40 tb

example : again (own [.deref 3 3 20]) = true := by decide +kernel
/-- An empty table, a false one, the load at another offset. -/
example : again empty = false := by decide +kernel
example : again wrong = false := by decide +kernel
example : again (own [.deref 3 4 20]) = false := by decide +kernel

/-- Loads of two addresses into the written cell `20`, each repeated without an instruction: no one entry has both. -/
noncomputable def both (tb : Tabs) : Bool :=
  verdictBy ([(11, .cell 20), (12, .cell 20), (13, .cell 20), (14, .cell 20)] ++ base)
    [.call 11 [n 2] [n 10], load 11 2 3, load 12 2 4, load 13 2 3, load 14 2 4, eq 10 11, eq 10 12, mul 9 13 14, rt]
    [one, .call [] ⟨11, 26, 27, 6, 28, [3], [20], none⟩, ld 3 3 20, ld 3 4 20, mu 20 20 5, ret] 40 tb

/-- The mark of the cell `20`: the walk lists its loads. -/
def mark : Tabs := ⟨codes fun c => bif Nat.beq c 20 then 7 else 0, .leaf 0⟩

example : both mark = true := by decide +kernel
example : both (own [.deref 3 3 20]) = false := by decide +kernel
example : both (own [.deref 3 4 20]) = false := by decide +kernel
example : again mark = true := by decide +kernel

/-! ## Shifted places

The address `30` of a run is kept as the frame's own frame pointer, in the cell `2`, shifted by the run's first cell. -/

/-- A load at `1` past the pointer `30`, by an instruction through the cell `2` at `off`. -/
noncomputable def fa (p : Loc) (run : List V) (l : List (Nat × Loc)) (off : Nat) : Option Bool :=
  ck ((30, p) :: l) [add 10 2 3, .atom (.frameAddr (n 30) run), load 12 30 1, mul 9 12 2, rt]
    [xo 3 4 20, ld 2 off 22, mu 22 3 5, ret]

def run : List V := [n 31, n 32, n 33]
def lr : List (Nat × Loc) := [(31, .cell 30), (32, .cell 31), (33, .cell 32)]

example : fa (.shifted 2 30) run lr 31 = some true := by decide +kernel
/-- The load's offset forgets the shift, or is off by one. -/
example : fa (.shifted 2 30) run lr 1 = some false := by decide +kernel
example : fa (.shifted 2 30) run lr 32 = some false := by decide +kernel
/-- The pointer is shifted by another cell than the run's first; from a cell that is not the frame's own frame
pointer. -/
example : fa (.shifted 2 29) run lr 30 = some false := by decide +kernel
example : fa (.shifted 6 30) run lr 31 = some false := by decide +kernel
/-- The run is not in consecutive cells, passes the end of the frame, is empty, or has a cell already written. -/
example : fa (.shifted 2 30) run [(31, .cell 30), (32, .cell 32), (33, .cell 31)] 31 = some false := by decide +kernel
example : fa (.shifted 2 38) run [(31, .cell 38), (32, .cell 39), (33, .cell 40)] 39 = some false := by decide +kernel
example : fa (.shifted 2 30) [] lr 31 = some false := by decide +kernel
example : fa (.shifted 2 20) run [(31, .cell 20), (32, .cell 21), (33, .cell 22)] 21 = some false := by decide +kernel

/-- The cell `2` times `g^30`, made a product in the cell `24`, `g^30 = 2^30`. -/
def mat30 (c : Nat) : List PStmt := [st 25 c, mu 2 25 24]
noncomputable def fam (p : Loc) (c x : Nat) : Option Bool :=
  ck ((30, p) :: lr) [.atom (.frameAddr (n 30) run), mul 9 30 2, rt] (mat30 c ++ [mu x 3 5, ret])

example : fam (.shifted 2 30) (2 ^ 30) 24 = some true := by decide +kernel
example : fam (.cell 24) (2 ^ 30) 24 = some true := by decide +kernel
/-- The product is by another power; the cell read is the pointer's, without its shift. -/
example : fam (.shifted 2 30) (2 ^ 29) 24 = some false := by decide +kernel
example : fam (.cell 24) (2 ^ 29) 24 = some false := by decide +kernel
example : fam (.shifted 2 30) (2 ^ 30) 2 = some false := by decide +kernel

/-- `11 = 30 · 30`, a product of two shifted values: the cell `24`, the cell `2` squared, times `g^60`. -/
noncomputable def pr (s : Nat) : Option Bool :=
  ck ((30, .shifted 2 30) :: (11, .shifted 24 s) :: lr) [.atom (.frameAddr (n 30) run), mul 11 30 30, load 12 11 2,
    mul 9 12 2, rt] [mu 2 2 24, ld 24 62 22, mu 22 3 5, ret]

example : pr 60 = some true := by decide +kernel
example : pr 30 = some false := by decide +kernel
/-- The shifts dropped: `11` in the cell `24` itself. -/
example : ck ((30, .shifted 2 30) :: (11, .cell 24) :: lr) [.atom (.frameAddr (n 30) run), mul 11 30 30, mul 9 11 2, rt]
    [mu 2 2 24, mu 24 3 5, ret] = some false := by decide +kernel

/-- A shifted argument of a call. -/
noncomputable def call (x : Nat) : Option Bool :=
  ck ((30, .shifted 2 30) :: lr) [.atom (.frameAddr (n 30) run), .call 11 [n 30, n 2] [n 10], mul 9 10 2, rt]
    (mat30 (2 ^ 30) ++ [.call [] ⟨11, 26, 27, 6, 28, [x, 3], [20], none⟩, mu 20 3 5, ret])

example : call 24 = some true := by decide +kernel
example : call 2 = some false := by decide +kernel

/-! ## Temporaries -/

/-- `range_check`: `x · y = k`, and the loads at `x` and `y` into the temporaries' cells. -/
noncomputable def rc (t1 t2 : Nat) (pb : List PStmt) : Option Bool :=
  ck [(13, .cell t1), (14, .cell t2)]
    [mul 10 2 3, .atom (.rangeCheck (n 2) (n 11) (n 13) (n 14) (n 10)), mul 9 11 2, rt]
    (mu 3 4 20 :: pb ++ [mu 21 3 5, ret])

example : rc 23 24 [ld 3 0 23, mu 3 21 20, ld 21 0 24] = some true := by decide +kernel
/-- A temporary in a value's cell, a load of another cell, the product of another value. -/
example : rc 20 24 [ld 3 0 20, mu 3 21 20, ld 21 0 24] = some false := by decide +kernel
example : rc 23 24 [ld 3 0 24, mu 3 21 20, ld 21 0 23] = some false := by decide +kernel
example : rc 23 24 [ld 3 0 23, mu 4 21 20, ld 21 0 24] = some false := by decide +kernel

end LeanVMTests.Compiler.Check.Functions
