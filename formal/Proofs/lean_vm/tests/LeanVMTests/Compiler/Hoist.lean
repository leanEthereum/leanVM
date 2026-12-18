import LeanVM.Compiler.Compile
import LeanVMTests.Programs.Fixes

/-!
# Where the back end reserves `HeapBuf`s, and what it rejects

On the programs of `LeanVMTests.Programs.Fixes` (`Compiler.Hoist`, after the Rust lowering's
`lower/hoist.rs` and its tests in `crates/zkdsl_compiler/tests/suite/layout.rs` at leanVM
`a60d88cadb`): every program there compiles; in `f`, the reservations of `x = HeapBuf(11)` and
`y = HeapBuf(13)`, `y` allocated after a call of `sq`, come before `sq`'s frame, in that order; a
`HeapBuf` that would pass one that stays, or that is not sized before the function's first call or
lies in a branch some run reaches after one, is an error naming it; and a witness stream's name is
one word of the hints' text form.
-/

open LeanVM.Core LeanVM.Dsl LeanVM.Compiler LeanVMTests.Programs

namespace LeanVMTests.Compiler.Hoist

/-- A test program compiled. -/
def compiled (t : TestProgram) : Except String Assembled :=
  t.elab.bind fun fns => compileTraced (fns.map (·.1))

/-- The error compiling `t` gives, empty if it compiles. -/
def errorOf (t : TestProgram) : String :=
  match compiled t with
  | .error e => e
  | .ok _ => ""

/-- Whether `s` contains `sub`. -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

#guard Fixes.all.all fun t => errorOf t == "" && (compiled t).toOption.isSome

/-- The sizes the `alloc` hints in `f` reserve, in code order. -/
def allocSizes (t : TestProgram) : List Nat :=
  match compiled t, t.elab with
  | .ok a, .ok fns =>
      match (fns.find? (·.1.name == "f")).bind fun e => a.fns.find? (·.1 == e.1.core.id) with
      | none => []
      | some (_, entry, len) =>
          (a.hints.toList.filter fun (pc, _) => entry ≤ pc && pc < entry + len).flatMap fun (_, hs) =>
            hs.filterMap fun
              | .alloc _ n => some n
              | _ => none
  | _, _ => []

#guard (List.range 2).all fun k =>
  match allocSizes (Fixes.keepOrder k) with
  | [11, 13, frame] => frame != 11 && frame != 13
  | _ => false

#guard (Fixes.rejected.take 3).all fun t => has (errorOf t) "ahead of the HeapBuf"
#guard (Fixes.rejected.drop 3).all fun t => has (errorOf t) "its size computed before that call"

/-- A program popping one entry of the stream `s`. -/
def popping (s : String) : TestProgram := Fixes.bare "popping" (do discard <| B.witnessCell s)

#guard errorOf (popping "ab") == "" && has (errorOf (popping "a b")) "no whitespace" &&
  has (errorOf (popping "")) "no whitespace"

end LeanVMTests.Compiler.Hoist
