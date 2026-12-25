import LeanVMTests.Programs.Run
import LeanVMTests.Programs.Fixes

/-!
# Main's front-end fixes, run on the interpreter

Each program of `LeanVMTests.Programs.Fixes` that compiles runs in the interpreter on its core IR,
with the inputs `crates/prover/lean_vm_core/tests/suite/fixes.rs` gives it on the Rust executor, and the two that
must fail fail: the fused `match` whose arguments run before its selector, and the assertion the
copy removal must keep.
-/

open LeanVM.Parameters LeanVM.Core LeanVMTests.Programs LeanVMTests.Programs.Run

namespace LeanVMTests.Programs.FixesRun

/-- Whether the program `name` runs on the public input `pi` and the streams `streams`. -/
def runs (name : String) (pi : List E := [0, 0]) (streams : List (String × List (List E)) := []) :
    Bool :=
  match Fixes.all.find? (·.name == name) with
  | some t => isOk (runTest { t with streams } pi)
  | none => false

#guard runs "fused_match_selector_first" && !runs "fused_match_arguments_first" &&
  runs "match_selector_first"

#guard runs "heap_buf_after_empty_block" (streams := [("x", [[gpowE 2]])]) &&
  runs "heap_buf_after_empty_arm" (streams := [("x", [[gpowE 1]])]) &&
  runs "heap_buf_after_chain" (streams := [("x", [[gpowE 0]])]) &&
  [0, 1].all fun e => runs "heap_buf_after_call_in_branch" (streams := [("a", [[gpowE e]])])

#guard runs "heap_buf_after_a_call" [litField 3, litField 3 * litField 3]

#guard (List.range 5).all fun k =>
  [(1, 1), (3, 2)].all fun (a, s) => runs s!"heap_buf_around_a_call_{k}" [litField a, litField s]

#guard (List.range 2).all fun k =>
  [1, 3].all fun a => runs s!"heap_bufs_keep_their_order_{k}" [litField a, 1]

#guard runs "copy_one_path" && runs "copy_arm_temporary" && runs "copy_assert_one_path" &&
  runs "copy_join" && !runs "copy_failing_assert"

end LeanVMTests.Programs.FixesRun
