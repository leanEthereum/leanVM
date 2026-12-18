import LeanVM.Guest.Expand

/-!
# Tests: the `keccak_row` reads that must be zero

The front end rejects what the compiler rejects (`keccak_row_reads_that_must_be_zero`,
`crates/zkdsl_compiler/tests/suite/stack_buf.rs` at leanVM `029b584a0d`): under `val` the message cells `3` and `4`, wholly
value bytes, are each a literal `0` or a frame cell a literal `0` was stored into; without `val` no
value slot is named.
-/

namespace LeanVMTests.Guest.KeccakRowReads

open LeanVM.Core hiding Program
open LeanVM.Guest LeanVM.Guest.Source

/-- A keyword argument, as the parser writes `key=value`. -/
def kw (key : String) (v : Expr) : Expr := .call s!"__kw_{key}" [v]

/-- `main` of the statements `body`, then `return`. -/
def mainOf (body : List StmtKind) : Program :=
  { funcs := [{ name := "main", params := [], returnShapes := [],
                body := (body ++ [StmtKind.ret []]).zipIdx.map fun (k, i) => Stmt.mk (i + 1) k,
                inline := false }],
    constArrays := [] }

/-- `z = StackBuf(4); z[0] = 0; z[1] = 5`, then a placed `keccak_row` under `val` whose message
cells `3` and `4` are `c3` and `c4`. -/
def valRow (c3 c4 : Expr) : Program :=
  mainOf [.let_ "s" (.stackBuf 2), .let_ "z" (.stackBuf 4),
    .store (.var "z") (.lit 0) (.lit 0), .store (.var "z") (.lit 1) (.lit 5),
    .let_ "out" (.stackBuf 2),
    .call "keccak_row" [.list [.lit 1, .lit 2, .lit 3, c3, c4, .index (.var "z") (.lit 1),
      .index (.var "z") (.lit 2), .index (.var "z") (.lit 3), .lit 0], .var "out",
      kw "x0" (.var "s"), kw "val" (.lit 1), kw "place" (.lit 0)]]

/-- A `keccak_row` under `two` naming the value slot `slot`. -/
def slotRow (slot : Expr) : Program :=
  mainOf [.let_ "s" (.stackBuf 2), .let_ "out" (.stackBuf 2),
    .call "keccak_row" [.list (List.replicate 9 (.lit 0)), .var "out", slot, kw "two" (.lit 1)]]

/-- Whether expanding `p` fails with a message containing `msg`. -/
def failsWith (p : Program) (msg : String) : Bool :=
  match Expand.expandProgram p with
  | .ok _ => false
  | .error e => (e.splitOn msg).length > 1

/-- Whether `p` expands. -/
def expands (p : Program) : Bool := (Expand.expandProgram p).toOption.isSome

#guard expands (valRow (.lit 0) (.index (.var "z") (.lit 0)))
#guard expands (valRow (.index (.var "z") (.lit 0)) (.lit 0))
#guard failsWith (valRow (.index (.var "s") (.lit 0)) (.lit 0)) "reads message cell 3 as value bytes"
#guard failsWith (valRow (.lit 0) (.index (.var "z") (.lit 1))) "reads message cell 4 as value bytes"
#guard failsWith (valRow (.lit 1) (.lit 0)) "reads message cell 3 as value bytes"
#guard failsWith (slotRow (kw "x0" (.var "s"))) "is read only under val=1"
#guard failsWith (slotRow (kw "x1" (.list [.lit 0, .lit 0]))) "is read only under val=1"

end LeanVMTests.Guest.KeccakRowReads
