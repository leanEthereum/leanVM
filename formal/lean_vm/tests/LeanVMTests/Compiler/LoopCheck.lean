import LeanVM.Compiler.LoopCheck
import LeanVMTests.Compiler.Moded

/-!
# The loop-shape check on the test programs

`Compiler.Complete.loopB` (`fnCheck`'s loop-shape clause) accepts every function of the compiler's
test programs as placed, and rejects a loop count at a call of a function that is no loop helper.
-/

open LeanVM.Core LeanVM.Compiler LeanVMTests.Programs LeanVMTests.Programs.Run LeanVMTests.Compiler.Moded

namespace LeanVMTests.Compiler.LoopCheck

/-- A program's loop table. -/
def loops (fns : List LeanVM.Frontend.Expand.Elab) : Loops :=
  loopTable (withConstTable (fns.map (·.1)))

/-- The loop counts of a program's call sites. -/
def counts (t : List LeanVM.Frontend.Expand.Elab) : List LoopCount :=
  (placed t).flatMap fun (_, pf) => (Complete.callSites pf.fn.body).filterMap (·.loop)

/-- A call of `f` reserving a constant run of two frames. -/
def loopCall (f : FnId) : PStmt :=
  .call [] ⟨f, 0, 0, 0, [], [], some (.constant 2), false⟩

/-- A conditional call of each callee of a loop count of `pf`, its guard no sum of its start and
its end. -/
def badSkips (pf : Placed) : List Stmt :=
  (Complete.callSites pf.fn.body).filterMap fun cs =>
    cs.loop.map fun _ => .callIf (V.param 0) cs.callee [V.param 0, V.param 1]

/-- The loop-shape check, on the programs. -/
def fileRuns : FileRuns := [
  ("every function has the loop shape, and not with a bad loop count", do
    let ps ← programs
    check "every function has the loop shape" (ps.all fun t => (placed t).all fun (tf, pf) =>
      Complete.loopFnB (loops t) tf && Complete.loopB (loops t) tf pf)
    check "some program has a loop helper" (ps.any fun t => (placed t).any fun (tf, _) => tf.core.loop)
    -- The check meets both kinds of loop count.
    check "a constant count" (ps.any fun t => (counts t).any fun | .constant _ => true | .bound .. => false)
    check "a bound count" (ps.any fun t => (counts t).any fun | .constant _ => false | .bound .. => true)
    check "a loop count at no loop helper is rejected" (ps.all fun t => (placed t).all fun (tf, pf) =>
      !Complete.loopB (loops t) tf { pf with fn := { pf.fn with body := loopCall 1 :: pf.fn.body } })
    -- An untaken loop call the check cannot bound is rejected.
    check "some loop call to skip" (ps.any fun t => (placed t).any fun (_, pf) => !(badSkips pf).isEmpty)
    check "an unbounded skip is rejected" (ps.all fun t => (placed t).all fun (tf, pf) => (badSkips pf).isEmpty ||
      !Complete.loopB (loops t) { tf with core := { tf.core with body := badSkips pf ++ tf.core.body } } pf))]

end LeanVMTests.Compiler.LoopCheck
