import LeanVM.Compiler.LoopCheck
import LeanVMTests.Compiler.Moded

/-!
# The loop-shape check on the test programs

`Compiler.Complete.loopB` (`fnCheck`'s loop-shape clause) accepts every function of the compiler's
test programs as placed, and rejects a loop count at a call of a function that is no loop helper.
-/

open LeanVM.Core LeanVM.Compiler LeanVMTests.Programs LeanVMTests.Compiler.Moded

namespace LeanVMTests.Compiler.LoopCheck

/-- A test program's loop table. -/
def loops (t : TestProgram) : Loops :=
  match t.elab with
  | .error _ => {}
  | .ok fns => loopTable (withConstTable (fns.map (·.1)))

#guard programs.all fun t => (placed t).all fun (tf, pf) =>
  Complete.loopFnB (loops t) tf && Complete.loopB (loops t) tf pf

-- Some test program has a loop helper.
#guard programs.any fun t => (placed t).any fun (tf, _) => tf.core.loop

/-- The loop counts of a test program's call sites. -/
def counts (t : TestProgram) : List LoopCount :=
  (placed t).flatMap fun (_, pf) => (Complete.callSites pf.fn.body).filterMap (·.loop)

-- The check meets both kinds of loop count.
#guard programs.any fun t => (counts t).any fun | .constant _ => true | .bound .. => false
#guard programs.any fun t => (counts t).any fun | .constant _ => false | .bound .. => true

/-- A call of `f` reserving a constant run of two frames. -/
def loopCall (f : String) : PStmt :=
  .call [] ⟨f, 0, 0, 0, [], [], some (.constant 2), false⟩

#guard programs.all fun t => (placed t).all fun (tf, pf) =>
  !Complete.loopB (loops t) tf { pf with fn := { pf.fn with body := loopCall "f" :: pf.fn.body } }

end LeanVMTests.Compiler.LoopCheck
