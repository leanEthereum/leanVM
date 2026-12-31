import LeanVM.Compiler.LoopCheck
import LeanVMTests.Compiler.Moded

/-!
# The loop-shape check on the test programs

`Compiler.Complete.loopB` (a clause of `Compiled.Cpl.ModedFacts`) accepts every function of the compiler's
test programs as placed, and rejects a loop count at a call of a function that is no loop helper, and a call or a fused
dispatch that reserves one frame for a loop helper.
-/

open LeanVM.Core LeanVM.Compiler LeanVMTests.Programs LeanVMTests.Compiler.Moded

namespace LeanVMTests.Compiler.LoopCheck

/-- A test program's loop table. -/
def loops (t : TestProgram) : Loops :=
  match t.elab with
  | .error _ => {}
  | .ok fns => loopTable (withConstTable (fns.map (·.1)))

#guard programs.all fun t => (placed t).all fun (tf, pf, _) =>
  Complete.loopFnB (loops t) tf && Complete.loopB (loops t) tf pf

-- Some test program has a loop helper.
#guard programs.any fun t => (placed t).any fun (tf, _) => tf.core.loop

/-- The loop counts of a test program's call sites. -/
def counts (t : TestProgram) : List LoopCount :=
  (placed t).flatMap fun (_, pf, _) => (Complete.callSites pf.fn.body).filterMap (·.loop)

-- The check meets both kinds of loop count.
#guard programs.any fun t => (counts t).any fun | .constant _ => true | .bound .. => false
#guard programs.any fun t => (counts t).any fun | .constant _ => false | .bound .. => true

/-- A call of `f` reserving a constant run of two frames. -/
def loopCall (f : String) : PStmt :=
  .call [] ⟨LeanVM.Dsl.fnCode f, 0, 0, 0, 0, 0, [], [], some (.constant 2), false⟩

#guard programs.all fun t => (placed t).all fun (tf, pf, _) =>
  !Complete.loopB (loops t) tf { pf with fn := { pf.fn with body := loopCall "f" :: pf.fn.body } }

/-- `pf` with the placed statement `s` in front. -/
def withFirst (pf : Placed) (s : PStmt) : Placed := { pf with fn := { pf.fn with body := s :: pf.fn.body } }

/-- The call sites of `pf` that reserve a run of frames: their callees are loop helpers. -/
def runSites (pf : Placed) : List CallSite := (Complete.callSites pf.fn.body).filter (·.loop.isSome)

-- A call of a loop helper that reserves one frame, no run, is rejected.
#guard programs.all fun t => (placed t).all fun (tf, pf, _) => (runSites pf).all fun cs =>
  !Complete.loopB (loops t) tf (withFirst pf (.call [] { cs with loop := none }))

-- A fused dispatch into a loop helper is rejected.
#guard programs.all fun t => (placed t).all fun (tf, pf, _) => (runSites pf).all fun cs =>
  !Complete.loopB (loops t) tf (withFirst pf (.dispatch [] [cs.callee] 0 0 0 0 0 0 0 [] []))

/-- A conditional call of each callee of a loop count of `pf`, its guard no sum of its start and
its end. -/
def badSkips (pf : Placed) : List Stmt :=
  (Complete.callSites pf.fn.body).filterMap fun cs =>
    cs.loop.map fun _ => .callIf (V.param 0) cs.callee [V.param 0, V.param 1]

-- An untaken loop call the check cannot bound is rejected.
#guard programs.any fun t => (placed t).any fun (_, pf, _) => !(badSkips pf).isEmpty
#guard programs.all fun t => (placed t).all fun (tf, pf, _) => (badSkips pf).isEmpty ||
  !Complete.loopB (loops t) { tf with core := { tf.core with body := badSkips pf ++ tf.core.body } } pf

end LeanVMTests.Compiler.LoopCheck
