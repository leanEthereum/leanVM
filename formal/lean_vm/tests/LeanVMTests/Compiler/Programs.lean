import LeanVM.Compiler.Invariants
import LeanVMTests.Programs.Run

/-!
# The back end on the compiler's test programs

Every test program (`LeanVMTests.Programs.basic`) expands and compiles, and the back end's
invariants hold of its traced expansion (`Compiler.invariants`); and the sizes of the compiled
programs are pinned. The exports `lake exe guest-backend export programs` writes are what the
Rust tests prove, and the whole guest is `lake exe guest-backend check`.
-/

open LeanVM.Guest LeanVM.Core LeanVM.Compiler LeanVM.Semantics LeanVMTests.Programs LeanVMTests.Programs.Run

namespace LeanVMTests.Compiler.Programs

/-- The back end's invariants hold of the traced expansion. -/
def checksPass (fns : List LeanVM.Frontend.Expand.Elab) : Bool :=
  match invariants (withConstTable (fns.map (·.1))) with
  | .ok checks => checks.all (·.2)
  | .error _ => false

/-- A compiled program's instructions, padded size and `main` frame. -/
def shape (fns : List LeanVM.Frontend.Expand.Elab) : Option (Nat × Nat × Nat) :=
  match compileTraced (fns.map (·.1)) with
  | .ok a => some (a.code.size, a.size, a.mainFrame)
  | .error _ => none

/-- The invariants and the shapes, on the test programs. -/
def fileRuns : FileRuns := [
  ("the invariants and the shapes", do
    let fns ← (← basic).mapM TestProgram.expand
    check "the invariants" (fns.all checksPass)
    check "the shapes" (fns.map shape ==
      [(64, 128, 27), (58, 64, 24), (42, 64, 14), (1048, 2048, 20), (49, 64, 13), (25, 32, 23),
       (16, 32, 17), (18, 32, 17), (69, 128, 27), (134, 256, 33), (68, 128, 24), (118, 128, 36)].map some))]

end LeanVMTests.Compiler.Programs
