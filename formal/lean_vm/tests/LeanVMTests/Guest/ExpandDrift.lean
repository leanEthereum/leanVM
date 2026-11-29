import LeanVM.Guest.Expand

/-!
# Tests: the compiler's decisions on the source, made by the front end

Programs on which the compiler and the front end decided differently: each limit or rule as the
compiler (`crates/zkdsl_compiler`) applies it, and a control the compiler accepts. The programs are
`parse`'s ASTs of the sources in each docstring's words.
-/

namespace LeanVMTests.Guest.ExpandDrift

open LeanVM.Guest LeanVM.Guest.Source

/-- `assert log x < 2^30`: the largest memory size, accepted. -/
def boundMax : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.let_ "x" (.gpow 5)),
        .mk 6 (.assertLt (.var "x") (.const 1073741824)),
        .mk 7 (.ret [])] }],
    []⟩

/-- `assert log x < 2^30 + 1`, past it. -/
def boundPastMax : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.let_ "x" (.gpow 5)),
        .mk 6 (.assertLt (.var "x") (.const 1073741825)),
        .mk 7 (.ret [])] }],
    []⟩

/-- A call of `main`. -/
def callMain : Program :=
  ⟨[
    { name := "f", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.call "main" []),
        .mk 6 (.ret [])] }, 
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 9 (.call "f" []),
        .mk 10 (.ret [])] }],
    []⟩

/-- An `@inline` `StackBuf(2)` parameter passed a `StackBuf(3)`. -/
def inlineShape : Program :=
  ⟨[
    { name := "f", params := [⟨"s", (.runtime (.stackBuf 2))⟩], returnShapes := [.scalar],
      inline := true,
      body := [
        .mk 6 (.ret [(.index (.var "s") (.lit 0))])] }, 
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 9 (.let_ "t" (.stackBuf 3)),
        .mk 10 (.store (.var "t") (.lit 0) (.lit 1)),
        .mk 11 (.let_ "r" (.call "f" [(.var "t")])),
        .mk 12 (.ret [])] }],
    []⟩

/-- The same passed a `StackBuf(2)`. -/
def inlineShapeOk : Program :=
  ⟨[
    { name := "f", params := [⟨"s", (.runtime (.stackBuf 2))⟩], returnShapes := [.scalar],
      inline := true,
      body := [
        .mk 6 (.ret [(.index (.var "s") (.lit 0))])] }, 
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 9 (.let_ "t" (.stackBuf 2)),
        .mk 10 (.store (.var "t") (.lit 0) (.lit 1)),
        .mk 11 (.let_ "r" (.call "f" [(.var "t")])),
        .mk 12 (.ret [])] }],
    []⟩

/-- `keccak(..., cap=s, pad_tail=1)`. -/
def capPadTail : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.let_ "s" (.stackBuf 13)),
        .mk 6 (.call "keccak" [(.list [(.lit 0), (.lit 0)]), (.list [(.lit 0), (.lit 0)]), (.var "s")]),
        .mk 7 (.let_ "t" (.stackBuf 4)),
        .mk 8 (.let_ "o" (.stackBuf 13)),
        .mk 9 (.call "keccak" [(.list [(.lit 0), (.lit 0)]), (.list [(.lit 0), (.lit 0)]), (.var "o"), (.call "__kw_tail" [(.var "t")]), (.call "__kw_cap" [(.var "s")]), (.call "__kw_pad_tail" [(.lit 1)])]),
        .mk 10 (.ret [])] }],
    []⟩

/-- The same without `pad_tail=`. -/
def capOk : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.let_ "s" (.stackBuf 13)),
        .mk 6 (.call "keccak" [(.list [(.lit 0), (.lit 0)]), (.list [(.lit 0), (.lit 0)]), (.var "s")]),
        .mk 7 (.let_ "t" (.stackBuf 4)),
        .mk 8 (.let_ "o" (.stackBuf 13)),
        .mk 9 (.call "keccak" [(.list [(.lit 0), (.lit 0)]), (.list [(.lit 0), (.lit 0)]), (.var "o"), (.call "__kw_tail" [(.var "t")]), (.call "__kw_cap" [(.var "s")])]),
        .mk 10 (.ret [])] }],
    []⟩

/-- A `match` whose arms are all `const(...)`, no function to dispatch to. -/
def constArms : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.match_ [(.var "r")] .gen [
          (.call "const" [(.lit 36893488147419103233)]),
          (.call "const" [(.lit 36893488147419103233)])]),
        .mk 6 (.assertEq (.var "r") (.lit 36893488147419103233)),
        .mk 7 (.ret [])] }],
    []⟩

/-- A `return` in `main` before its last statement. -/
def returnInMain : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.let_ "x" (.lit 1)),
        .mk 6 (.ite true (.var "x") (.lit 1) [
          .mk 7 (.ret [])] [] false),
        .mk 8 (.assertEq (.var "x") (.lit 2)),
        .mk 9 (.ret [])] }],
    []⟩

/-- `return 1 / (x + 2)` in `main`: a value `main` would never compute (#936). -/
def returnValueInMain : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 5 (.letHintWitness "x" "x"),
        .mk 6 (.ret [(.fdiv (.lit 1) (.add (.var "x") (.lit 2)))])] }],
    []⟩

/-- The same division bound first, and a bare `return`: the compiler accepts it. -/
def returnBareInMain : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.letHintWitness "x" "x"),
        .mk 6 (.let_ "y" (.fdiv (.lit 1) (.add (.var "x") (.lit 2)))),
        .mk 7 (.ret [])] }],
    []⟩

/-- `one() ** 0`, where `one` pops a witness and asserts. -/
def zeroPower : Program :=
  ⟨[
    { name := "one", params := [], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 5 (.letHintWitness "x" "x"),
        .mk 6 (.assertEq (.var "x") (.lit 1)),
        .mk 7 (.ret [(.var "x")])] }, 
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 10 (.let_ "y" (.pow (.call "one" []) (.lit 0))),
        .mk 11 (.ret [])] }],
    []⟩

/-- A store through `hb * GEN ** (2^128 - 1)`, past every buffer. -/
def aliasOverflow : Program :=
  ⟨[
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 5 (.let_ "hb" (.heapBuf 8)),
        .mk 6 (.let_ "row" (.mul (.var "hb") (.gpow 340282366920938463463374607431768211455))),
        .mk 7 (.store (.var "row") (.gpow 2) (.lit 5)),
        .mk 8 (.ret [])] }],
    []⟩

/-- A `StackBuf(2^32 - 1)` parameter, whose call area outgrows `u32`. -/
def callArea : Program :=
  ⟨[
    { name := "wide", params := [⟨"s", (.runtime (.stackBuf 4294967295))⟩, ⟨"i", (.runtime .scalar)⟩], returnShapes := [.scalar],
      inline := false,
      body := [
        .mk 5 (.ret [(.var "i")])] }, 
    { name := "main", params := [], returnShapes := [],
      inline := false,
      body := [
        .mk 8 (.ret [])] }],
    []⟩

/-- Whether the front end expands `p`. -/
def accepts (p : Program) : Bool :=
  match Expand.expandProgram p with
  | .ok _ => true
  | .error _ => false

/-- Whether `main`'s expansion calls `f`. -/
def mainCalls (p : Program) (f : String) : Bool :=
  match Expand.expandProgramN p with
  | .ok (main :: _) => main.body.any fun
      | .call g _ _ => g == f
      | _ => false
  | _ => false

#guard accepts boundMax
#guard !accepts boundPastMax
#guard !accepts callMain
#guard !accepts inlineShape
#guard accepts inlineShapeOk
#guard !accepts capPadTail
#guard accepts capOk
#guard accepts constArms
#guard !accepts returnInMain
#guard !accepts returnValueInMain
#guard accepts returnBareInMain
#guard mainCalls zeroPower "one"
#guard !accepts aliasOverflow
#guard !accepts callArea

end LeanVMTests.Guest.ExpandDrift
