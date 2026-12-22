import LeanVM.Compiler.Check.Complete.Check

/-!
# The three checks on small states, by the kernel

The value `i` has the cell `10 + i`. The values `0` to `16` are known, in cells written on every path.
-/

namespace LeanVMTests.Compiler.Check.Atoms

open LeanVM.Core LeanVM.Semantics LeanVM.Compiler LeanVM.Compiler.CheckC

def v (i : Nat) : V := ⟨[], 0, i⟩

def e : Env := ⟨fun x => some (.cell (10 + x.idx)), 64, 2, 0, fun _ => false, [], []⟩

def W : Nat := (2 ^ 17 - 1) <<< 10 ||| 15

def st : CSt := ⟨W, W, 2 ^ 17 - 1, {}, {}⟩

/-- The check after the drain, as the walk calls it: accepted, no instruction left. -/
def takes (a : Atom) (ps : List PStmt) : Bool :=
  match atomC e (drain e st ps).1 (drain e st ps).2 a with
  | some (_, []) => true
  | _ => false

/-! `assert_in_k` -/

example : takes (.assertInK (v 0) (v 1)) [.op [] (.set 40 (.const 0 0 0)), .op [] (.jump 40 10 11)] = true := by
  decide +kernel

/-- The condition is `1`: the jump would be taken. -/
example : takes (.assertInK (v 0) (v 1)) [.op [] (.set 40 (.const 1 0 0)), .op [] (.jump 40 10 11)] = false := by
  decide +kernel

/-- The second operand is another value's cell. -/
example : takes (.assertInK (v 0) (v 1)) [.op [] (.set 40 (.const 0 0 0)), .op [] (.jump 40 10 12)] = false := by
  decide +kernel

/-! `assert a != b` -/

example : takes (.assertNe (v 0) (v 1) (v 20)) [.op [] (.mul 10 11 30), .op [] (.set 30 (.const 1 0 0))] = true := by
  decide +kernel

/-- The product is known already. -/
example : takes (.assertNe (v 0) (v 1) (v 2)) [.op [] (.mul 10 11 12), .op [] (.set 12 (.const 1 0 0))] = true := by
  decide +kernel

/-- The product is set to `0`. -/
example : takes (.assertNe (v 0) (v 1) (v 20)) [.op [] (.mul 10 11 30), .op [] (.set 30 (.const 0 0 0))] = false := by
  decide +kernel

/-- The product is of another value. -/
example : takes (.assertNe (v 0) (v 1) (v 20)) [.op [] (.mul 10 12 30), .op [] (.set 30 (.const 1 0 0))] = false := by
  decide +kernel

/-! `KECCAK` -/

def fl : KeccakFlags := { state := true }

def ins : List V := (List.range 17).map v

def outs (i : Nat) : List V := (List.range 13).map fun k => v (i + k)

example : takes (.keccak ins (outs 20) fl) [.op [] (.keccak 10 11 12 13 14 18 19 30 23 25 fl)] = true := by
  decide +kernel

/-- The output run overlaps the inputs' cells: a second writer. -/
example : takes (.keccak ins ((List.range 13).map fun k => v (17 + k)) fl)
    [.op [] (.keccak 10 11 12 13 14 18 19 26 23 25 fl)] = false := by decide +kernel

/-- An output cell is written already, its value not known. -/
example : (ckKeccak ins (outs 20) fl e (st.wr 35) [.op [] (.keccak 10 11 12 13 14 18 19 30 23 25 fl)]).isNone =
    true := by decide +kernel

/-- An output is known in its cell. -/
example : (ckKeccak ins (outs 20) fl e ((st.wr 35).know (v 25))
    [.op [] (.keccak 10 11 12 13 14 18 19 30 23 25 fl)]).isSome = true := by decide +kernel

/-- The flags differ. -/
example : takes (.keccak ins (outs 20) fl)
    [.op [] (.keccak 10 11 12 13 14 18 19 30 23 25 { state := true, odd := true })] = false := by decide +kernel

/-- The run passes the end of the frame. -/
example : takes (.keccak ins (outs 45) fl) [.op [] (.keccak 10 11 12 13 14 18 19 55 23 25 fl)] = false := by
  decide +kernel

end LeanVMTests.Compiler.Check.Atoms
