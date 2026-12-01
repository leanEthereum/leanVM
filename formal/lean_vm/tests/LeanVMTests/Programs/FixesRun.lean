import LeanVMTests.Programs.Run

/-!
# Main's front-end fixes, run on the interpreter

Each program of `LeanVMTests.Programs.fixes` runs in the interpreter on its core IR, with the
inputs `crates/zkdsl/tests/suite/fixes.rs` gives it on the Rust executor, and the two that must
fail fail: the fused `match` whose arguments run before its selector, and the assertion the copy
removal must keep. The programs the front end refuses (`refused`) are refused, each with its error.
-/

open LeanVM.Parameters LeanVM.Core LeanVMTests.Programs LeanVMTests.Programs.Run

namespace LeanVMTests.Programs.FixesRun

/-- Whether the program `name` runs on the public input `pi` and the streams `streams`. -/
def runsOn (name : String) (pi : List E := [0, 0]) (streams : List (String × List (List E)) := []) :
    IO Bool := do
  match (← fixes).find? (·.name == name) with
  | some t => passes t { publicInput := pi, streams }
  | none => throw (IO.userError s!"no program {name} among the fixes")

/-- The fixes, run. -/
def fileRuns : FileRuns := [
  ("the selector first", do
    check "the selector first" ((← runsOn "fused_match_selector_first") &&
      !(← runsOn "fused_match_arguments_first") && (← runsOn "match_selector_first"))),
  ("after a block, an arm, a chain, a call in a branch", do
    check "after a block, an arm, a chain" ((← runsOn "heap_buf_after_empty_block" (streams := [("x", [[gpowE 2]])])) &&
      (← runsOn "heap_buf_after_empty_arm" (streams := [("x", [[gpowE 1]])])) &&
      (← runsOn "heap_buf_after_chain" (streams := [("x", [[gpowE 0]])])))
    for e in [0, 1] do
      check "after a call in a branch" (← runsOn "heap_buf_after_call_in_branch" (streams := [("a", [[gpowE e]])]))),
  ("after a call", do check "after a call" (← runsOn "heap_buf_after_a_call" [litField 3, litField 3 * litField 3])),
  ("around a call, in their order", do
    for k in List.range 5 do
      for (a, s) in [(1, 1), (3, 2)] do
        check s!"around a call {k}" (← runsOn s!"heap_buf_around_a_call_{k}" [litField a, litField s])
    for k in List.range 2 do
      for a in [1, 3] do
        check s!"keep their order {k}" (← runsOn s!"heap_bufs_keep_their_order_{k}" [litField a, 1])),
  ("a full-width Const argument", do
    check "a full-width Const argument" (← runsOn "const_full_width" [litField (2 ^ 64 + 1), 0])),
  ("the refused programs", do
    let rs ← refused
    check "every refused program is there" (rs.length == refusedNames.length)
    for (t, msg) in rs do
      let err ← try discard t.expand; pure "" catch e => pure (toString e)
      check s!"{t.name} is refused" ((err.splitOn msg).length > 1)),
  ("copies", do
    check "copies" ((← runsOn "copy_one_path") && (← runsOn "copy_arm_temporary") &&
      (← runsOn "copy_assert_one_path") && (← runsOn "copy_join") && !(← runsOn "copy_failing_assert")))]

end LeanVMTests.Programs.FixesRun
