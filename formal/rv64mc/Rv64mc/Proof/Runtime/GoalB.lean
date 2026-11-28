/-
  Rv64mc.Proof.Runtime.GoalB

  Two goal selectors for the no-abort proofs, which pick out the goals their new preconditions add among the
  executor's: tests on the goal's syntax, since `show` against a sealed or budget definition unifies with every goal
  and can exhaust the recursion depth on the executor's terms (an exception `try` does not catch).

  * `unfold_in c`: unfolds the constant `c` in the goal, failing unless the goal mentions it;
  * `target_mul_lt`: fails unless the goal is `a * b < c`.
-/

import Lean

namespace Rv64mc.Proof.Runtime.GoalB

open Lean Elab Tactic Meta

/-- **`unfold_in c`**: unfolds `c` in the goal, failing unless the goal mentions it. -/
elab "unfold_in " c:ident : tactic => do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless (t.find? (·.isConstOf n)).isSome do throwError "unfold_in: no {n}"
  replaceMainGoal [← g.replaceTargetDefEq (← deltaExpand t (· == n))]

/-- **`target_mul_lt`**: fails unless the goal is `a * b < c`. -/
elab "target_mul_lt" : tactic => do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``LT.lt 4 && t.appFn!.appArg!.isAppOf ``HMul.hMul do throwError "target_mul_lt"
  replaceMainGoal [← g.replaceTargetDefEq t]

end Rv64mc.Proof.Runtime.GoalB
