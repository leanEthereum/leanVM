import LeanVM.Guest.Expand

/-!
# Tests: the programs the front end refuses as the compiler does

For each rule by which the compiler refuses a program, its test program refused with the rule's own
message, and a control differing only in the offending detail, accepted. The programs are the
syntax trees `guest-export` writes for the compiler's sources in each docstring, and the compiler's
side of each rule is in its own tests (`crates/zkdsl_compiler/tests/suite/miscompiles.rs` at leanVM `029b584a0d`,
`stack_buf.rs`).
-/

namespace LeanVMTests.Guest.ExpandDrift

open LeanVM.Guest LeanVM.Guest.Source

/-- Whether expanding `p` fails with an error that contains `msg`. -/
def failsWith (p : Program) (msg : String) : Bool :=
  match Expand.expandProgram p with
  | .ok _ => false
  | .error e => (e.splitOn msg).length > 1

/-- Whether the front end expands `p`. -/
def expands (p : Program) : Bool := (Expand.expandProgram p).toOption.isSome

/-- `x = 1; if x == 1: return; assert x == 2; return`: a `return` in `main` before its last
statement. -/
def returnInMain : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.let_ "x" (.lit 1)),
        .mk 3 (.ite true (.var "x") (.lit 1) [
          .mk 4 (.ret [])] [] false),
        .mk 5 (.assertEq (.var "x") (.lit 2)),
        .mk 6 (.ret [])] }],
    []⟩

/-- The same with `y = 2` in place of the nested `return`. -/
def returnInMainOk : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.let_ "x" (.lit 1)),
        .mk 3 (.ite true (.var "x") (.lit 1) [
          .mk 4 (.let_ "y" (.lit 2))] [] false),
        .mk 5 (.assertEq (.var "x") (.lit 2)),
        .mk 6 (.ret [])] }],
    []⟩

/-- `x = hint_witness("x"); return check(x)` in `main`, `check` asserting `v == 1`: a `return`
with a value in `main`. -/
def returnValueInMain : Program :=
  ⟨[
    { name := "check", params := [⟨"v", (.runtime .scalar)⟩], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 2 (.assertEq (.var "v") (.lit 1)),
        .mk 3 (.ret [(.var "v")])] },
    { name := "main", params := [], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 6 (.letHintWitness "x" "x"),
        .mk 7 (.ret [(.call "check" [(.var "x")])])] }],
    []⟩

/-- The same with `y = check(x)` and a bare `return`. -/
def returnValueInMainOk : Program :=
  ⟨[
    { name := "check", params := [⟨"v", (.runtime .scalar)⟩], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 2 (.assertEq (.var "v") (.lit 1)),
        .mk 3 (.ret [(.var "v")])] },
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 6 (.letHintWitness "x" "x"),
        .mk 7 (.let_ "y" (.call "check" [(.var "x")])),
        .mk 8 (.ret [])] }],
    []⟩

/-- `hb = HeapBuf(8); row = hb * GEN ** (2^128 - 1); row[GEN ** 2] = 5`: a heap index past
`u128`. -/
def heapIndexPastU128 : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.let_ "hb" (.heapBuf 8)),
        .mk 3 (.let_ "row" (.mul (.var "hb") (.gpow 340282366920938463463374607431768211455))),
        .mk 4 (.store (.var "row") (.gpow 2) (.lit 5)),
        .mk 5 (.ret [])] }],
    []⟩

/-- The same with `row = hb * GEN ** 1`. -/
def heapIndexOk : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.let_ "hb" (.heapBuf 8)),
        .mk 3 (.let_ "row" (.mul (.var "hb") (.gpow 1))),
        .mk 4 (.store (.var "row") (.gpow 2) (.lit 5)),
        .mk 5 (.ret [])] }],
    []⟩

/-- `def wide(s: StackBuf(4294967295), i)`: a call area of `2^32` cells or more. -/
def callArea : Program :=
  ⟨[
    { name := "wide", params := [⟨"s", (.runtime (.stackBuf 4294967295))⟩, ⟨"i", (.runtime .scalar)⟩],
      returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 2 (.ret [(.var "i")])] },
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.ret [])] }],
    []⟩

/-- The same with `s: StackBuf(4)`. -/
def callAreaOk : Program :=
  ⟨[
    { name := "wide", params := [⟨"s", (.runtime (.stackBuf 4))⟩, ⟨"i", (.runtime .scalar)⟩],
      returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 2 (.ret [(.var "i")])] },
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.ret [])] }],
    []⟩

/-- `s = StackBuf(4294967295)` in `main`: a frame of `2^32` cells or more. -/
def frame : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.let_ "s" (.stackBuf 4294967295)),
        .mk 3 (.ret [])] }],
    []⟩

/-- The same with `s = StackBuf(4)`. -/
def frameOk : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.let_ "s" (.stackBuf 4)),
        .mk 3 (.ret [])] }],
    []⟩

/-- `def f(): main()`, which `main` calls: a call of `main`. -/
def callMain : Program :=
  ⟨[
    { name := "f", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.call "main" []),
        .mk 3 (.ret [])] },
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 6 (.call "f" []),
        .mk 7 (.ret [])] }],
    []⟩

/-- The same with `f` calling `def g(): return` instead. -/
def callMainOk : Program :=
  ⟨[
    { name := "g", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 2 (.ret [])] },
    { name := "f", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.call "g" []),
        .mk 6 (.ret [])] },
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 9 (.call "f" []),
        .mk 10 (.ret [])] }],
    []⟩

/-- `@inline def f(s: StackBuf(2))` called with `t = StackBuf(3)`. -/
def inlineShape : Program :=
  ⟨[
    { name := "f", params := [⟨"s", (.runtime (.stackBuf 2))⟩], returnShapes := [.scalar],
      inline := true,
      body := [
        .mk 3 (.ret [(.index (.var "s") (.lit 0))])] },
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 6 (.let_ "t" (.stackBuf 3)),
        .mk 7 (.store (.var "t") (.lit 0) (.lit 1)),
        .mk 8 (.let_ "r" (.call "f" [(.var "t")])),
        .mk 9 (.ret [])] }],
    []⟩

/-- The same with `t = StackBuf(2)`. -/
def inlineShapeOk : Program :=
  ⟨[
    { name := "f", params := [⟨"s", (.runtime (.stackBuf 2))⟩], returnShapes := [.scalar],
      inline := true,
      body := [
        .mk 3 (.ret [(.index (.var "s") (.lit 0))])] },
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 6 (.let_ "t" (.stackBuf 2)),
        .mk 7 (.store (.var "t") (.lit 0) (.lit 1)),
        .mk 8 (.let_ "r" (.call "f" [(.var "t")])),
        .mk 9 (.ret [])] }],
    []⟩

#guard failsWith returnInMain "`return` in `main` is allowed only as its last statement"
#guard expands returnInMainOk
#guard failsWith returnValueInMain "`return` in `main` takes no value"
#guard expands returnValueInMainOk
#guard failsWith heapIndexPastU128 "out of bounds (HeapBuf size 8)"
#guard expands heapIndexOk
#guard failsWith callArea "a call's arguments and returns outgrow 2^32 frame cells"
#guard expands callAreaOk
-- `expandProgramBinds` (`guest-core --names`) checks the call area before it lays out the
-- parameters, as `expandProgram` does.
#guard match Expand.expandProgramBinds callArea with
  | .ok _ => false
  | .error e => (e.splitOn "a call's arguments and returns outgrow 2^32 frame cells").length > 1
#guard (Expand.expandProgramBinds callAreaOk).toOption.isSome
#guard failsWith frame "the frame outgrows 2^32 cells"
#guard expands frameOk
#guard failsWith callMain "`main` is the entry point, so it cannot be called"
#guard expands callMainOk
#guard failsWith inlineShape "is a StackBuf(2), got a StackBuf(3)"
#guard expands inlineShapeOk

end LeanVMTests.Guest.ExpandDrift
