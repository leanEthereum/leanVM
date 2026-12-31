import LeanVM.Compiler.Check.Complete.Check

/-!
# Accepted and rejected calls

Each line is evaluated by the kernel. The function is 1 (`main`), 7 or 9, of parameters `v 0`, `v 1` in cells 3 and 4
and no returned word, a frame of 99 cells; 7 is a registered loop helper, 9 is not. The frame's own frame pointer is in
cell 2, but in `main`. `one` puts `1` in cell 12. The parameter 1 is the constant 5.
-/

namespace LeanVMTests.Compiler.Check.Calls

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.CheckC

def v (n : Nat) : V := ⟨[], 0, n⟩

/-- `v n` is in the cell `n + 3`. -/
noncomputable def env (id : FnId) : Env :=
  ⟨.ofRow 1 ((List.range 64).map fun i => packLoc (some (.cell (i + 3)))), ⟨.leaf 0, .leaf 0⟩, 99, id,
    Nat.beq id 7, [], [(1, 5, 0, 0)], []⟩

noncomputable def st (id : FnId) (ops : List PStmt) : CSt :=
  (drain (env id) ops ((initC (env id) [v 0, v 1] header).getD default)).1

def one : PStmt := .op [] (.set 12 (.const 1 0 0))

def back (r : Option Res) : Bool := match r with
  | some (.fall _ []) => true
  | _ => false

def rets (r : Option Res) : Bool := match r with
  | some .ret => true
  | _ => false

/-! ## A call that comes back: `callIf (v 0) f [v 1]` -/

noncomputable def go (id f : FnId) (s : CallSite) : Bool :=
  back (ckS (env id) (.callIf (v 0) f [v 1]) [] (st id [one]) [.call [] s])

example : go 9 5 ⟨5, 30, 31, 3, 32, [4], [], none⟩ = true := by decide +kernel
-- another callee, condition, argument, no argument, a returned cell
example : go 9 5 ⟨6, 30, 31, 3, 32, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 31, 12, 32, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 31, 3, 32, [3], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 31, 3, 32, [], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 31, 3, 32, [4], [40], none⟩ = false := by decide +kernel
-- the next frame's pointer in a written cell, in the entry's, out of the frame; the entry in a written cell
example : go 9 5 ⟨5, 12, 31, 3, 32, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 30, 3, 32, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 99, 31, 3, 32, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 4, 3, 32, [4], [], none⟩ = false := by decide +kernel
-- the return address in a written cell, in the next frame's pointer's, in the entry's, out of the frame
example : go 9 5 ⟨5, 30, 31, 3, 12, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 31, 3, 30, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 31, 3, 31, [4], [], none⟩ = false := by decide +kernel
example : go 9 5 ⟨5, 30, 31, 3, 99, [4], [], none⟩ = false := by decide +kernel
-- cell 2 does not hold the frame's own frame pointer: from the state `main` starts in, where it holds nothing, and from
-- that state with the constant `1` set there, which is the frame's own frame pointer in `main` only
example : back (ckS (env 9) (.callIf (v 0) 5 [v 1]) [] (st 1 [one])
    [.call [] ⟨5, 30, 31, 3, 32, [4], [], none⟩]) = false := by decide +kernel
example : back (ckS (env 9) (.callIf (v 0) 5 [v 1]) [] (st 1 [.op [] (.set 2 (.const 1 0 0)), one])
    [.call [] ⟨5, 30, 31, 3, 32, [4], [], none⟩]) = false := by decide +kernel
-- in `main`, cell 2 holds nothing before `main` sets it to its own frame pointer, the constant `1`
example : go 1 5 ⟨5, 30, 31, 3, 32, [4], [], none⟩ = false := by decide +kernel
example : back (ckS (env 1) (.callIf (v 0) 5 [v 1]) [] (st 1 [.op [] (.set 2 (.const 1 0 0)), one])
    [.call [] ⟨5, 30, 31, 3, 32, [4], [], none⟩]) = true := by decide +kernel
-- a run of frames reserved for the callee: `Complete.loopB` says which callees take one, not this walk
example : go 9 7 ⟨7, 30, 31, 3, 32, [4], [], some (.constant 4)⟩ = true := by decide +kernel
-- a call of the function itself
example : go 9 9 ⟨9, 30, 31, 3, 32, [4], [], none⟩ = false := by decide +kernel

/-! ## The next frame of the run: `callIf (v 0) f [v 0, v 1]`, `return []`, the frame's own frame pointer in cell 2 -/

noncomputable def next (id : FnId) (k : KVal) (a b n : Nat) (ps : List PStmt) : Bool :=
  rets (closingC (v 0) id [v 0, v 1] (env id) (st id [])
    (.op [] (.set 10 k) :: .op [] (.mul a b n) :: one :: ps))

def lp (g nfp entry oc one : Nat) (las : List Nat) (cs : List (Nat × Nat × Nat × Nat)) : List PStmt :=
  [.loopNext [] g nfp entry oc one las cs, .ret [] 12]

example : next 7 .frameSize 2 10 11 (lp 7 11 30 3 12 [3, 4] []) = true := by decide +kernel
example : next 7 .frameSize 10 2 11 (lp 7 11 30 3 12 [3, 4] []) = true := by decide +kernel
-- a constant parameter by its limbs, by others, at another position
example : next 7 .frameSize 2 10 11 (lp 7 11 30 3 12 [3, 4] [(1, 5, 0, 0)]) = true := by decide +kernel
example : next 7 .frameSize 2 10 11 (lp 7 11 30 3 12 [3, 4] [(1, 6, 0, 0)]) = false := by decide +kernel
example : next 7 .frameSize 2 10 11 (lp 7 11 30 3 12 [3, 4] [(0, 5, 0, 0)]) = false := by decide +kernel
-- the pointer: not the frame's size, not the frame's own frame pointer, in a written cell, another cell than the
-- call's
example : next 7 (.const 99 0 0) 2 10 11 (lp 7 11 30 3 12 [3, 4] []) = false := by decide +kernel
example : next 7 .frameSize 3 10 11 (lp 7 11 30 3 12 [3, 4] []) = false := by decide +kernel
example : next 7 .frameSize 2 10 4 (lp 7 4 30 3 12 [3, 4] []) = false := by decide +kernel
example : next 7 .frameSize 2 10 11 (lp 7 13 30 3 12 [3, 4] []) = false := by decide +kernel
-- the callee, the entry's cell, the condition, the cell of one, the arguments
example : next 7 .frameSize 2 10 11 (lp 5 11 30 3 12 [3, 4] []) = false := by decide +kernel
example : next 7 .frameSize 2 10 11 (lp 7 11 10 3 12 [3, 4] []) = false := by decide +kernel
example : next 7 .frameSize 2 10 11 (lp 7 11 30 4 12 [3, 4] []) = false := by decide +kernel
example : next 7 .frameSize 2 10 11 (lp 7 11 30 3 10 [3, 4] []) = false := by decide +kernel
example : next 7 .frameSize 2 10 11 (lp 7 11 30 3 12 [4, 3] []) = false := by decide +kernel
-- no `return` after it, a helper not registered
example : next 7 .frameSize 2 10 11 [.loopNext [] 7 11 30 3 12 [3, 4] []] = false := by decide +kernel
example : next 9 .frameSize 2 10 11 (lp 9 11 30 3 12 [3, 4] []) = false := by decide +kernel
-- the closing call placed as a call that comes back
example : rets (closingC (v 0) 7 [v 0, v 1] (env 7) (st 7 [])
    [.call [] ⟨7, 30, 31, 3, 32, [3, 4], [], none⟩, one, .ret [] 12]) = false := by decide +kernel

end LeanVMTests.Compiler.Check.Calls
