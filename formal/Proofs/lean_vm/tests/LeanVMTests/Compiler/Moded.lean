import LeanVM.Compiler.Moded
import LeanVM.Compiler.Compile
import LeanVMTests.Programs.Basic
import LeanVMTests.Programs.Vm
import LeanVMTests.Programs.Fixes

/-!
# The modedness check on the test programs

`Compiler.modedB` (a clause of `Compiled.Cpl.ModedFacts`) accepts every function of the compiler's test
programs (`Programs.Basic`, `Programs.Vm`, `Programs.Fixes`) as placed, and rejects each of them
with an instruction in front that reads cells nothing wrote. The hints are the back end's (`hoistFns`);
the check refuses a `HeapBuf` reservation left after a callee's frame, where the hoisting moves one.
-/

open LeanVM.Core LeanVM.Compiler LeanVMTests.Programs

namespace LeanVMTests.Compiler.Moded

/-- A test program's functions with their placements and their code with hints (none if it does not place). -/
def placed (t : TestProgram) : List (TracedFn × Placed × Lowered) :=
  match t.elab with
  | .error _ => []
  | .ok fns =>
      let p := withConstTable (fns.map (·.1))
      match placeProgram p with
      | .error _ => []
      | .ok (pls, _) =>
          match hoistFns (sigTable p) (pls.map (·.fn)) with
          | .ok fns => p.zip (pls.zip fns)
          | .error _ => []

/-- The test programs. -/
def programs : List TestProgram := Basic.all ++ Vm.all ++ Fixes.all

#guard programs.all fun t => !(placed t).isEmpty

#guard programs.all fun t => (placed t).all fun (tf, pf, l) => modedB tf pf l.hintsAt

#guard programs.all fun t => (placed t).all fun (tf, pf, l) =>
  !modedB tf { pf with fn := { pf.fn with body := .op [] (.xor 4096 4097 4098) :: pf.fn.body } }
    fun i => l.hintsAt (i - 1)

/-- The functions whose hints the back end moves, on the hints where their statements have them. -/
def late : List (TracedFn × Placed × Lowered) :=
  (programs.flatMap placed).filter fun (_, pf, l) => l.code.map (·.hints) != (emitFn pf.fn).1.code.map (·.hints)

#guard !late.isEmpty && late.all fun (tf, pf, _) => !modedB tf pf (emitFn pf.fn).1.hintsAt

end LeanVMTests.Compiler.Moded
