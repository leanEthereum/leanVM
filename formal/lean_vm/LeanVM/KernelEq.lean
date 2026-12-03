/-
  LeanVM.KernelEq

  `kernel_eq`, the tactic: an `=` closed by `rfl`, the two sides' definitional equality checked by
  the kernel only.
-/

module

public meta import Lean.Elab.Tactic.Basic

/-!
# `kernel_eq`, the tactic

An equation between two terms that reduce to one value, such as the state a fold of array writes
builds over symbolic lanes and that state written out, is `rfl`, but the elaborator's check of it
unfolds the fields' arithmetic instances and runs out of heartbeats, and `simp` evaluates it
position by position. `kernel_eq` closes `a = b` by `Eq.refl a` without the elaborator's check: the
kernel checks `a` and `b` definitionally equal when the declaration is added, and a failure fails
the declaration. Unlike `kernel_rfl` (`LeanVM.Guest.KernelRfl`), the goal may hold local
hypotheses.
-/

public meta section

namespace LeanVM

open Lean Elab Tactic Meta

/-- `kernel_eq`: close `a = b` by `rfl`, `a` and `b`'s definitional equality checked by the kernel
only, when the declaration is added. -/
elab "kernel_eq" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, a, _) := ty.eq? | throwError "kernel_eq: not an `=`{indentExpr ty}"
  if ty.hasMVar then
    throwError "kernel_eq: the goal has metavariables{indentExpr ty}"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

end LeanVM
