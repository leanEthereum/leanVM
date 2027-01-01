import LeanVM.Compiler.Invariants
import LeanVMTests.Programs.Basic

/-!
# The back end on the compiler's test programs

Every test program (`LeanVMTests.Programs.Basic`) elaborates and compiles, and the back end's
invariants hold of its traced elaboration (`Compiler.invariants`); and the sizes of the compiled
programs are pinned. The exports `lake exe guest-backend export programs` writes are what the
Rust tests prove, and the guest itself is checked by `lake exe guest-traced --check`.
-/

open LeanVM.Guest LeanVM.Core LeanVM.Compiler LeanVM.Semantics LeanVMTests.Programs

namespace LeanVMTests.Compiler.Programs

/-- The back end's invariants hold of the traced elaboration. -/
def checksPass (t : TestProgram) : Bool :=
  match t.elab with
  | .ok fns =>
      match invariants (withConstTable (fns.map (·.1))) with
      | .ok checks => checks.all (·.2)
      | .error _ => false
  | .error _ => false

#guard Basic.all.all checksPass

/-- A compiled program's instructions, padded size and `main` frame. -/
def shape (t : TestProgram) : Option (Nat × Nat × Nat) :=
  match t.elab.bind fun fns => compileTraced (fns.map (·.1)) with
  | .ok a => some (a.code.size, a.size, a.mainFrame)
  | .error _ => none

#guard Basic.all.map shape ==
  [(66, 128, 27), (60, 64, 24), (42, 64, 14), (1048, 2048, 20), (48, 64, 12), (22, 32, 20), (14, 16, 15),
   (16, 32, 15), (18, 32, 102), (121, 128, 197), (102, 128, 167), (68, 128, 26), (156, 256, 33), (14, 16, 10),
   (69, 128, 25), (116, 128, 33), (15, 16, 9)].map some

end LeanVMTests.Compiler.Programs
