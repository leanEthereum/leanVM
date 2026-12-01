import LeanVM.Compiler.Moded
import LeanVM.Compiler.Compile
import LeanVMTests.Programs.Run

/-!
# The modedness check on the test programs

`Compiler.modedB` (`fnCheck`'s last clause) accepts every function of the compiler's test
programs (`basic`, `vm`, `fixes`) as placed, and rejects each of them with an instruction in front
that reads cells nothing wrote.
-/

open LeanVM.Core LeanVM.Compiler LeanVMTests.Programs LeanVMTests.Programs.Run

namespace LeanVMTests.Compiler.Moded

/-- A program's functions with their placements (none if it does not place). -/
def placed (fns : List LeanVM.Frontend.Expand.Elab) : List (TracedFn × Placed) :=
  let p := withConstTable (fns.map (·.1))
  match placeProgram p with
  | .ok (pls, _) => p.zip pls
  | .error _ => []

/-- The test programs, expanded. -/
def programs : IO (List (List LeanVM.Frontend.Expand.Elab)) := do
  ((← basic) ++ (← vm) ++ (← fixes)).mapM TestProgram.expand

/-- The modedness check, on the programs. -/
def fileRuns : FileRuns := [
  ("every function is moded, and not with an unwritten read", do
    let ps ← programs
    check "every program places" (ps.all fun t => !(placed t).isEmpty)
    check "every function is moded" (ps.all fun t => (placed t).all fun (tf, pf) => modedB tf pf)
    check "an unwritten read is not moded" (ps.all fun t => (placed t).all fun (tf, pf) =>
      !modedB tf { pf with fn := { pf.fn with body := .op [] (.xor 4096 4097 4098) :: pf.fn.body } }))]

end LeanVMTests.Compiler.Moded
