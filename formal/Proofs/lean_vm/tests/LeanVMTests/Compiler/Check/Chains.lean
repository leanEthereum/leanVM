import LeanVM.Compiler.Check.Complete.Frame.Slices

/-!
# Tests of chains of two stages or more

Every line is evaluated by the kernel: a function accepted, then corrupted, one thing at a time.
-/

namespace LeanVMTests.Compiler.Check.Chains

open LeanVM LeanVM.Core LeanVM.Core.Memory LeanVM.Compiler LeanVM.Semantics LeanVM.Compiler.CheckC

/-- The value `i`. -/
def n (i : Nat) : V := ⟨[], 0, i⟩

/-- The places: the value `i` in the cell `c` for each `(i, c)`. -/
def places (l : List (Nat × Nat)) (v : V) : Option Loc :=
  match l with
  | [] => none
  | (i, c) :: l => bif Nat.beq v.idx i then some (.cell c) else places l v

def op (o : LOp) : PStmt := .op [] o
def one : PStmt := op (.set 12 (.const 1 0 0))
def self1 : PStmt := op (.deref 13 0 0 .fp)
def self2 : PStmt := op (.deref 13 0 14 .cell)
/-- An arm's way into the table `nf`, at the selector in the cell `x`. -/
def into (x nf e : Nat) : List PStmt := [op (.slot x nf e), op (.jump 12 e 14)]
def toJoin : List PStmt := [op (.jump 12 30 14)]

def pl : List (Nat × Nat) := [(2, 2), (3, 3), (10, 20), (11, 21), (12, 4), (13, 40), (14, 41)]

/-- Two parameters, one word returned, in the cell `4`. -/
def ck (l : List (Nat × Nat)) (body : List Stmt) (pb : List PStmt) : Bool :=
  checkC { P := places l } ⟨9, [n 2, n 3], body⟩ ⟨9, one :: self1 :: self2 :: pb, 60⟩

/-- The two stages of `f`: the first's arms set `10`, the second's `11`. -/
def a0 : List Stmt := [.atom (.copy (n 10) (n 2))]
def a1 : List Stmt := [.atom (.add (n 10) (n 2) (n 3))]
def b0 : List Stmt := [.atom (.mul (n 11) (n 10) (n 2))]
def b1 : List Stmt := [.atom (.add (n 11) (n 10) (n 2))]
def pa0 : List PStmt := [op (.mul 2 12 20)]
def pa1 : List PStmt := [op (.xor 2 3 20)]
def pb0 : List PStmt := [op (.mul 20 2 21)]
def pb1 : List PStmt := [op (.xor 20 2 21)]
def chain (stages : List (List (List PStmt))) : PStmt := .chain [] 30 2 31 12 14 [0, 2, 4] stages
def fin : List Stmt := [.atom (.add (n 12) (n 11) (n 10)), .ret [n 12]]
def pfin : List PStmt := [op (.xor 21 20 4), .ret [] 12]

/-- `f` with the arm `x`, `px` in the place of the first stage's first, `y`, `py` of the second's last, `z`, `pz` the
statements after the chain. -/
def f (x : List Stmt) (px : List PStmt) (y : List Stmt) (py : List PStmt) (z : List Stmt) (pz : List PStmt) : Bool :=
  ck pl (.match_ (n 2) [x, a1] :: .match_ (n 3) [b0, y] :: z)
    (chain [[px, pa1 ++ into 3 2 33], [pb0 ++ toJoin, py]] :: pz)

example : f a0 (pa0 ++ into 3 2 32) b1 pb1 fin pfin = true := by decide +kernel

/-! ## Cells and values across a chain

`13`, in the cell `40`, is set by the first stage's first arm only. -/

def a0' : List Stmt := a0 ++ [.atom (.mul (n 13) (n 2) (n 2))]
def pa0' : List PStmt := pa0 ++ [op (.mul 2 2 40)] ++ into 3 2 32

example : f a0' pa0' b1 pb1 fin pfin = true := by decide +kernel
-- the cell written again after the chain, by an instruction no atom takes; another cell
example : f a0' pa0' b1 pb1 (.atom (.mul (n 14) (n 3) (n 3)) :: fin) (op (.mul 3 3 41) :: pfin) = true := by
  decide +kernel
def pl' : List (Nat × Nat) := [(2, 2), (3, 3), (10, 20), (11, 21), (12, 4), (13, 40), (14, 40)]
/-- `14` in the cell of `13`, set after the chain. -/
def again (x : List Stmt) (px : List PStmt) : Bool :=
  ck pl' (.match_ (n 2) [x, a1] :: .match_ (n 3) [b0, b1] :: .atom (.mul (n 14) (n 3) (n 3)) :: fin)
    (chain [[px, pa1 ++ into 3 2 33], [pb0 ++ toJoin, pb1]] :: op (.mul 3 3 40) :: pfin)
example : again a0' pa0' = false := by decide +kernel
example : again a0 (pa0 ++ into 3 2 32) = true := by decide +kernel
-- the cell written again by an arm of the next stage
def again2 (x : List Stmt) (px : List PStmt) : Bool :=
  ck pl' (.match_ (n 2) [x, a1] :: .match_ (n 3) [b0, b1 ++ [.atom (.mul (n 14) (n 3) (n 3))]] :: fin)
    (chain [[px, pa1 ++ into 3 2 33], [pb0 ++ toJoin, pb1 ++ [op (.mul 3 3 40)]]] :: pfin)
example : again2 a0' pa0' = false := by decide +kernel
example : again2 a0 (pa0 ++ into 3 2 32) = true := by decide +kernel
-- the value read after the chain, or in the next stage, one arm not setting it
def fin13 : List Stmt := [.atom (.add (n 12) (n 11) (n 13)), .ret [n 12]]
def pfin13 : List PStmt := [op (.xor 21 40 4), .ret [] 12]
example : f a0' pa0' b1 pb1 fin13 pfin13 = false := by decide +kernel
example : f a0' pa0' [.atom (.add (n 11) (n 13) (n 2))] [op (.xor 40 2 21)] fin pfin = false := by decide +kernel
-- the other arm returning, every path that goes on has it
def ret1 (z : List Stmt) (pz : List PStmt) : Bool :=
  ck pl (.match_ (n 2) [a0', [.atom (.copy (n 12) (n 3)), .ret [n 12]]] :: .match_ (n 3) [b0, b1] :: z)
    (chain [[pa0', [op (.mul 3 12 4), .ret [] 12]], [pb0 ++ toJoin, pb1]] :: pz)
example : ret1 fin13 pfin13 = true := by decide +kernel

/-! ## The way from a stage to the next -/

-- another selector, another table, a jump to another cell, no way out, the way to the join
example : f a0 (pa0 ++ into 2 2 32) b1 pb1 fin pfin = false := by decide +kernel
example : f a0 (pa0 ++ into 3 0 32) b1 pb1 fin pfin = false := by decide +kernel
example : f a0 (pa0 ++ [op (.slot 3 2 32), op (.jump 12 31 14)]) b1 pb1 fin pfin = false := by decide +kernel
example : f a0 pa0 b1 pb1 fin pfin = false := by decide +kernel
example : f a0 (pa0 ++ toJoin) b1 pb1 fin pfin = false := by decide +kernel
-- the entry's cell written before, by the arm or by the head
example : f a0 (pa0 ++ into 3 2 20) b1 pb1 fin pfin = false := by decide +kernel
example : f a0 (pa0 ++ into 3 2 31) b1 pb1 fin pfin = false := by decide +kernel
-- the last stage's arms: the last falls into the join
example : f a0 (pa0 ++ into 3 2 32) b1 (pb1 ++ toJoin) fin pfin = false := by decide +kernel
example : f a0 (pa0 ++ into 3 2 32) b1 (pb1 ++ into 3 2 34) fin pfin = false := by decide +kernel
-- more stages than `match`es, fewer, a statement between them
def st1 : List (List PStmt) := [pa0 ++ into 3 2 32, pa1 ++ into 3 2 33]
def st2 : List (List PStmt) := [pb0 ++ toJoin, pb1]
example : ck pl (.match_ (n 2) [a0, a1] :: .match_ (n 3) [b0, b1] :: fin) (chain [st1, st2, st2] :: pfin) = false := by
  decide +kernel
example : ck pl (.match_ (n 2) [a0, a1] :: .match_ (n 3) [b0, b1] :: fin) (chain [st1] :: pfin) = false := by
  decide +kernel
example : ck pl (.match_ (n 2) [a0, a1] :: .atom (.touch (n 14) (n 2)) :: .match_ (n 3) [b0, b1] :: fin)
  (chain [st1, st2] :: pfin) = false := by decide +kernel

/-! ## The next selector, set by the arms -/

/-- The second selector is `10`, which the first stage's arms set; `x`, `px` its last arm. -/
def sel (x : List Stmt) (px : List PStmt) : Bool :=
  ck pl (.match_ (n 2) [a0, x] :: .match_ (n 10) [[.atom (.copy (n 12) (n 3))], [.atom (.add (n 12) (n 2) (n 3))]]
    :: [.ret [n 12]]) (chain [[pa0 ++ into 20 2 32, px],
      [op (.mul 3 12 4) :: toJoin, [op (.xor 2 3 4)]]] :: [.ret [] 12])
example : sel a1 (pa1 ++ into 20 2 32) = true := by decide +kernel
example : sel [] (into 20 2 32) = false := by decide +kernel

end LeanVMTests.Compiler.Check.Chains
