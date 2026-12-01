import LeanVM.Compiler.Compile
import LeanVMTests.Programs.Run

/-!
# Where the back end reserves `HeapBuf`s, and what it rejects

On the programs of `LeanVMTests.Programs.fixes` (`Compiler.Hoist`, after the Rust lowering's
`lower/hoist.rs` and its tests in `crates/zkdsl_compiler/tests/suite/layout.rs` at leanVM
`a60d88cadb`): every program there compiles; in `f`, the reservations of `x = HeapBuf(11)` and
`y = HeapBuf(13)`, `y` allocated after a call of `sq`, come before `sq`'s frame, in that order; a
`HeapBuf` that would pass one that stays, or that is not sized before the function's first call or
lies in a branch some run reaches after one, is an error naming it; and a witness stream's name is
one word of the hints' text form.
-/

open LeanVM.Core LeanVM.Compiler LeanVMTests.Programs LeanVMTests.Programs.Run
open LeanVM.Frontend.Source (Func Program)

namespace LeanVMTests.Compiler.Hoist

/-- The error compiling `fns` gives, empty if it compiles. -/
def errorOf (fns : List LeanVM.Frontend.Expand.Elab) : String :=
  match compileTraced (fns.map (·.1)) with
  | .error e => e
  | .ok _ => ""

/-- Whether `s` contains `sub`. -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- The sizes the `alloc` hints in `f` reserve, in code order. -/
def allocSizes (fns : List LeanVM.Frontend.Expand.Elab) : List Nat :=
  match compileTraced (fns.map (·.1)) with
  | .error _ => []
  | .ok a =>
      match a.fns.find? (·.1 == "f") with
      | none => []
      | some (_, entry, len) =>
          (a.hints.toList.filter fun (pc, _) => entry ≤ pc && pc < entry + len).flatMap fun (_, hs) =>
            hs.filterMap fun
              | .alloc _ n => some n
              | _ => none

/-- The reservations and the rejections, on the fixes. -/
def fileRuns : FileRuns := [
  ("the fixes compile, their HeapBufs in order, and the rejected are rejected", do
    let fs : List TestProgram ← fixes
    for t in fs do check s!"{t.name} compiles" (errorOf (← t.expand) == "")
    for k in List.range 2 do
      let some t := fs.find? (fun t : TestProgram => t.name == s!"heap_bufs_keep_their_order_{k}")
        | check "no such program" false
      check s!"the order {k}" (match allocSizes (← t.expand) with
        | [11, 13, frame] => frame != 11 && frame != 13
        | _ => false)
    let rs : List TestProgram ← rejected
    check "every rejected program is there" (rs.length == rejectedNames.length)
    for t in rs.take 3 do check s!"{t.name} is rejected" (has (errorOf (← t.expand)) "ahead of the HeapBuf")
    for t in rs.drop 3 do
      check s!"{t.name} is rejected" (has (errorOf (← t.expand)) "its size computed before that call"))]

/-- `main` popping one entry of the stream `s`. -/
def poppingMain (s : String) : Func where
  name := "main"
  params := []
  returnShapes := []
  body := [.mk 1 (.letHintWitness "x" s)]
  inline := false

/-- `main` popping one entry of the stream `s`, expanded. -/
def popping (s : String) : Except LeanVM.Frontend.Expand.Error (List LeanVM.Frontend.Expand.Elab) :=
  (LeanVM.Frontend.Expand.expandAll ⟨[poppingMain s], []⟩).map (·.map (·.elab))

#guard (popping "ab").toOption.map errorOf == some "" &&
  ((popping "a b").toOption.map fun fns => has (errorOf fns) "no whitespace") == some true &&
  ((popping "").toOption.map fun fns => has (errorOf fns) "no whitespace") == some true

end LeanVMTests.Compiler.Hoist
