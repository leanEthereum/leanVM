import LeanVM.Compiler.Check.Complete.Check
import LeanVM.Core.Word

/-!
# Functions `checkC` accepts and refuses

Every line is evaluated by the kernel. Each group has a function accepted, then the same with one thing wrong.
Function `9` has the parameters `2` and `3`, in the cells `2` and `3`, and returns one word, in the cell `4`. The cell
`5` holds `1`, the cell `7` the frame's own pointer.
-/

set_option maxRecDepth 20000

namespace LeanVMTests.Compiler.Check.Functions

open LeanVM LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Semantics LeanVM.Compiler.CheckC

def n (i : Nat) : V := ⟨[], 0, i⟩
def op (o : LOp) : PStmt := .op [] o
def one : PStmt := op (.set 5 (.const 1 0 0))
def self1 : PStmt := op (.deref 6 0 0 .fp)
def self2 : PStmt := op (.deref 6 0 7 .cell)
def ret : PStmt := .ret [] 5

def places (l : List (Nat × Loc)) (v : V) : Option Loc :=
  match l with
  | [] => none
  | (i, c) :: l => bif Nat.beq v.idx i then some c else places l v

/-- The parameters and `r = 9` in the return cell; `10`, `11`, … in the cells `20`, `21`, … -/
def base : List (Nat × Loc) :=
  [(2, .cell 2), (3, .cell 3), (9, .cell 4), (10, .cell 20), (11, .cell 21), (12, .cell 22), (13, .cell 23),
    (30, .cell 30), (31, .cell 31)]

/-- `l` before the usual places. -/
def ck (l : List (Nat × Loc)) (body : List Stmt) (pb : List PStmt) (size : Nat := 40) : Bool :=
  checkC { P := places (l ++ base) } ⟨9, [n 2, n 3], body⟩ ⟨9, one :: self1 :: self2 :: pb, size⟩

def add (d a b : Nat) : Stmt := .atom (.add (n d) (n a) (n b))
def mul (d a b : Nat) : Stmt := .atom (.mul (n d) (n a) (n b))
def eq (a b : Nat) : Stmt := .atom (.assertEq (n a) (n b))
def const (d : Nat) (c : Parameters.E) : Stmt := .atom (.const (n d) c)
def load (d p off : Nat) : Stmt := .atom (.load (n d) (n p) off)
def rt : Stmt := .ret [n 9]
def xo (a b c : Nat) : PStmt := op (.xor a b c)
def mu (a b c : Nat) : PStmt := op (.mul a b c)
def st (c x : Nat) : PStmt := op (.set c (.const x 0 0))
def ld (p off c : Nat) : PStmt := op (.deref p off c .cell)

/-! ## One writer, and the write before the read -/

example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 4, ret] = true := by decide +kernel
/-- Two values in one cell. -/
example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, mul 9 10 2, rt]
    [xo 2 3 20, mu 2 3 20, mu 20 2 4, ret] = false := by
  decide +kernel
/-- The two instructions exchanged: `20` is read before it is written. -/
example : ck [] [add 10 2 3, mul 9 10 2, rt] [mu 20 2 4, xo 2 3 20, ret] = false := by decide +kernel
/-- The cell `20` is never written. -/
example : ck [] [add 10 2 3, mul 9 10 2, rt] [mu 20 2 4, ret] = false := by decide +kernel
/-- A value over a parameter. -/
example : ck [(10, .cell 2)] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 2, mu 2 2 4, ret] = false := by decide +kernel
/-- A value over the header, and past the frame. -/
example : ck [(10, .cell 1)] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 1, mu 1 2 4, ret] = false := by decide +kernel
example : ck [(10, .cell 40)] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 40, mu 40 2 4, ret] = false := by decide +kernel
/-- Another operand; another operation; an instruction no atom asks for, on written cells. -/
example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 2 2 20, mu 20 2 4, ret] = false := by decide +kernel
example : ck [] [add 10 2 3, mul 9 10 2, rt] [mu 2 3 20, mu 20 2 4, ret] = false := by decide +kernel
example : ck [] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 4, xo 2 3 4, ret] = false := by decide +kernel
/-- The value returned is not in the return cell. -/
example : ck [(9, .cell 24)] [add 10 2 3, mul 9 10 2, rt] [xo 2 3 20, mu 20 2 24, ret] = false := by decide +kernel

/-! ## Constants -/

example : ck [] [const 10 (word 5 0 0), mul 9 10 2, rt] [st 20 5, mu 20 2 4, ret] = true := by decide +kernel
/-- The wrong constant. -/
example : ck [] [const 10 (word 5 0 0), mul 9 10 2, rt] [st 20 6, mu 20 2 4, ret] = false := by decide +kernel
example : ck [] [const 10 (word 5 0 1), mul 9 10 2, rt] [st 20 5, mu 20 2 4, ret] = false := by decide +kernel
/-- One cell for two equal constants; for two different ones. -/
example : ck [(11, .cell 20)] [const 10 (word 5 0 0), const 11 (word 5 0 0), mul 9 10 11, rt]
    [st 20 5, mu 20 20 4, ret] = true := by decide +kernel
example : ck [(11, .cell 20)] [const 10 (word 5 0 0), const 11 (word 6 0 0), mul 9 10 11, rt]
    [st 20 5, mu 20 20 4, ret] = false := by decide +kernel

/-! ## Joined values: a cell written twice, the second time an assertion -/

example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, eq 10 11, mul 9 10 2, rt]
    [xo 2 3 20, mu 2 3 20, mu 20 2 4, ret] = true := by decide +kernel
/-- With a branch before the values, which may return. -/
example : ck [(11, .cell 20)] [.ite (n 2) [mul 9 2 2, rt] [], add 10 2 3, mul 11 2 3, eq 10 11, mul 9 10 2, rt]
    [.ite [] 2 25 7 [mu 2 2 4, ret] false 0 0 [], xo 2 3 20, mu 2 3 20, mu 20 2 4, ret] = true := by decide +kernel
/-- The equality is of other values; it comes after a branch that may return. -/
example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, eq 10 2, mul 9 10 2, rt]
    [xo 2 3 20, mu 2 3 20, mu 20 5 2, mu 20 2 4, ret] = false := by decide +kernel
example : ck [(11, .cell 20)] [add 10 2 3, mul 11 2 3, .ite (n 2) [mul 9 2 2, rt] [], eq 10 11, mul 9 10 2, rt]
    [xo 2 3 20, mu 2 3 20, .ite [] 2 25 7 [mu 2 2 4, ret] false 0 0 [], mu 20 2 4, ret] = false := by decide +kernel

/-! ## Branches

`if x == 0: a else: b`, then the rest. `10` is set by both arms. -/

def br (a b : List PStmt) : PStmt := .ite [] 2 25 7 a true 26 5 b

example : ck [(11, .cell 20)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 2 3, rt]
    [br [xo 2 3 20] [mu 2 3 20], mu 2 3 4, ret] = true := by decide +kernel
/-- A cell written in one arm, then again after the join. -/
example : ck [(12, .cell 20)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 2 3 20] [mu 2 3 21], mu 2 2 20, mu 2 3 4, ret] = false := by decide +kernel
example : ck [(12, .cell 21)] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 2 3 20] [mu 2 3 21], mu 2 2 21, mu 2 3 4, ret] = false := by decide +kernel
/-- The same if the arm that writes it returns. -/
example : ck [(12, .cell 20)] [.ite (n 2) [add 10 2 3, mul 9 10 2, rt] [mul 11 2 3], mul 12 2 2, mul 9 2 3, rt]
    [br [xo 2 3 20, mu 20 2 4, ret] [mu 2 3 21], mu 2 2 20, mu 2 3 4, ret] = true := by decide +kernel
/-- A cell written in one arm only, then read. -/
example : ck [] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 10 3, rt]
    [br [xo 2 3 20] [mu 2 3 21], mu 20 3 4, ret] = false := by decide +kernel
/-- The two arms exchanged. -/
example : ck [] [.ite (n 2) [add 10 2 3] [mul 11 2 3], mul 9 2 3, rt]
    [br [mu 2 3 21] [xo 2 3 20], mu 2 3 4, ret] = false := by decide +kernel
/-- An `if` with nothing in either arm. -/
example : ck [] [.ite (n 2) [] [], mul 9 2 3, rt] [.ite [] 2 25 7 [] true 26 5 [], mu 2 3 4, ret] = true := by
  decide +kernel
/-- The cell of the branch's target is a value's. -/
example : ck [] [add 10 2 3, .ite (n 2) [] [], mul 9 2 3, rt]
    [xo 2 3 20, .ite [] 2 20 7 [] true 26 5 [], mu 2 3 4, ret] = false := by decide +kernel
/-- The branch is on another value; its frame pointer is not the frame's. -/
example : ck [] [.ite (n 2) [] [], mul 9 2 3, rt] [.ite [] 3 25 7 [] true 26 5 [], mu 2 3 4, ret] = false := by
  decide +kernel
example : ck [] [.ite (n 2) [] [], mul 9 2 3, rt] [.ite [] 2 25 5 [] true 26 5 [], mu 2 3 4, ret] = false := by
  decide +kernel

/-! ## Loads -/

example : ck [] [load 10 2 3, load 11 2 3, mul 9 10 2, rt] [ld 2 3 20, ld 2 3 21, mu 20 2 4, ret] = true := by
  decide +kernel
/-- One cell for two loads of one address; of two addresses. -/
example : ck [(11, .cell 20)] [load 10 2 3, load 11 2 3, mul 9 10 11, rt] [ld 2 3 20, mu 20 20 4, ret] = true := by
  decide +kernel
example : ck [(11, .cell 20)] [load 10 2 3, load 11 2 4, mul 9 10 11, rt] [ld 2 3 20, mu 20 20 4, ret] = false := by
  decide +kernel
example : ck [(11, .cell 20)] [load 10 2 3, load 11 3 3, mul 9 10 11, rt] [ld 2 3 20, mu 20 20 4, ret] = false := by
  decide +kernel
/-- The wrong offset, the wrong pointer. -/
example : ck [] [load 10 2 3, mul 9 10 2, rt] [ld 2 4 20, mu 20 2 4, ret] = false := by decide +kernel
example : ck [] [load 10 2 3, mul 9 10 2, rt] [ld 3 3 20, mu 20 2 4, ret] = false := by decide +kernel

/-! ## Shifted places

The address `30` of a run is kept as the frame's own pointer, in the cell `7`, shifted by the run's first cell. -/

/-- A load at `1` past the pointer `30`, by an instruction through the cell `7` at `off`. -/
def fa (p : Loc) (run : List V) (l : List (Nat × Loc)) (off : Nat) : Bool :=
  ck ((30, p) :: l) [add 10 2 3, .atom (.frameAddr (n 30) run), load 12 30 1, mul 9 12 2, rt]
    [xo 2 3 20, ld 7 off 22, mu 22 2 4, ret]

def run : List V := [n 31, n 32, n 33]
def lr : List (Nat × Loc) := [(31, .cell 30), (32, .cell 31), (33, .cell 32)]

example : fa (.shifted 7 30) run lr 31 = true := by decide +kernel
/-- The load's offset forgets the shift, or is off by one. -/
example : fa (.shifted 7 30) run lr 1 = false := by decide +kernel
example : fa (.shifted 7 30) run lr 32 = false := by decide +kernel
/-- The pointer is shifted by another cell than the run's first; from a cell that is not the frame's own pointer. -/
example : fa (.shifted 7 29) run lr 30 = false := by decide +kernel
example : fa (.shifted 5 30) run lr 31 = false := by decide +kernel
/-- The run is not in consecutive cells, passes the end of the frame, is empty, or has a cell already written. -/
example : fa (.shifted 7 30) run [(31, .cell 30), (32, .cell 32), (33, .cell 31)] 31 = false := by decide +kernel
example : fa (.shifted 7 38) run [(31, .cell 38), (32, .cell 39), (33, .cell 40)] 39 = false := by decide +kernel
example : fa (.shifted 7 30) [] lr 31 = false := by decide +kernel
example : fa (.shifted 7 20) run [(31, .cell 20), (32, .cell 21), (33, .cell 22)] 21 = false := by decide +kernel

/-- `7 · g^30` made a product in the cell `24`, `g^30 = 2^30`. -/
def mat30 (c : Nat) : List PStmt := [st 25 c, mu 7 25 24]
def fam (p : Loc) (c x : Nat) : Bool :=
  ck ((30, p) :: lr) [.atom (.frameAddr (n 30) run), mul 9 30 2, rt] (mat30 c ++ [mu x 2 4, ret])

example : fam (.shifted 7 30) (2 ^ 30) 24 = true := by decide +kernel
example : fam (.cell 24) (2 ^ 30) 24 = true := by decide +kernel
/-- The product is by another power; the cell read is the pointer's, without its shift. -/
example : fam (.shifted 7 30) (2 ^ 29) 24 = false := by decide +kernel
example : fam (.cell 24) (2 ^ 29) 24 = false := by decide +kernel
example : fam (.shifted 7 30) (2 ^ 30) 7 = false := by decide +kernel

/-- `11 = 30 · 30`, a product of two shifted values: the cell `24`, `7 · 7`, times `g^60`. -/
def pr (s : Nat) : Bool :=
  ck ((30, .shifted 7 30) :: (11, .shifted 24 s) :: lr) [.atom (.frameAddr (n 30) run), mul 11 30 30, load 12 11 2,
    mul 9 12 2, rt] [mu 7 7 24, ld 24 62 22, mu 22 2 4, ret]

example : pr 60 = true := by decide +kernel
example : pr 30 = false := by decide +kernel
/-- The shifts dropped: `11` in the cell `24` itself. -/
example : ck ((30, .shifted 7 30) :: (11, .cell 24) :: lr) [.atom (.frameAddr (n 30) run), mul 11 30 30, mul 9 11 2, rt]
    [mu 7 7 24, mu 24 2 4, ret] = false := by decide +kernel

/-- A shifted argument of a call. -/
def call (x : Nat) : Bool :=
  ck ((30, .shifted 7 30) :: lr) [.atom (.frameAddr (n 30) run), .call 11 [n 30, n 2] [n 10], mul 9 10 2, rt]
    (mat30 (2 ^ 30) ++ [.call [] ⟨11, 26, 27, 5, [x, 2], [20], none, false⟩, mu 20 2 4, ret])

example : call 24 = true := by decide +kernel
example : call 7 = false := by decide +kernel

/-! ## Temporaries -/

/-- `range_check`: `x · y = k`, and the loads at `x` and `y` into the temporaries' cells. -/
def rc (t1 t2 : Nat) (pb : List PStmt) : Bool :=
  ck [(13, .cell t1), (14, .cell t2)]
    [mul 10 2 3, .atom (.rangeCheck (n 2) (n 11) (n 13) (n 14) (n 10)), mul 9 11 2, rt]
    (mu 2 3 20 :: pb ++ [mu 21 2 4, ret])

example : rc 23 24 [ld 2 0 23, mu 2 21 20, ld 21 0 24] = true := by decide +kernel
/-- A temporary in a value's cell, a load of another cell, the product of another value. -/
example : rc 20 24 [ld 2 0 20, mu 2 21 20, ld 21 0 24] = false := by decide +kernel
example : rc 23 24 [ld 2 0 24, mu 2 21 20, ld 21 0 23] = false := by decide +kernel
example : rc 23 24 [ld 2 0 23, mu 3 21 20, ld 21 0 24] = false := by decide +kernel

end LeanVMTests.Compiler.Check.Functions
