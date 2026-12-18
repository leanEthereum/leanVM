import LeanVM.Compiler.Moded
import LeanVM.Compiler.Compile
import LeanVMTests.Programs.Basic
import LeanVMTests.Programs.Vm
import LeanVMTests.Programs.Fixes

/-!
# The modedness check on the test programs

`Compiler.modedB` (`fnCheck`'s last clause) accepts every function of the compiler's test
programs (`Programs.Basic`, `Programs.Vm`, `Programs.Fixes`) as placed, and rejects each of them
with an instruction in front that reads cells nothing wrote.
-/

open LeanVM.Core LeanVM.Compiler LeanVMTests.Programs

namespace LeanVMTests.Compiler.Moded

/-- A test program's functions with their placements (none if it does not place). -/
def placed (t : TestProgram) : List (TracedFn × Placed) :=
  match t.elab with
  | .error _ => []
  | .ok fns =>
      let p := withConstTable (fns.map (·.1))
      match placeProgram p with
      | .ok (pls, _) => p.zip pls
      | .error _ => []

/-- The test programs. -/
def programs : List TestProgram := Basic.all ++ Vm.all ++ Fixes.all

#guard programs.all fun t => !(placed t).isEmpty

#guard programs.all fun t => (placed t).all fun (tf, pf) => modedB tf pf

#guard programs.all fun t => (placed t).all fun (tf, pf) =>
  !modedB tf { pf with fn := { pf.fn with body := .op [] (.xor 4096 4097 4098) :: pf.fn.body } }

end LeanVMTests.Compiler.Moded
