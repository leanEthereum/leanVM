module

public meta import Lean.Elab.Tactic.Basic

/-!
# `heavy_decide`, the heavy-check tactic

The prover's proofs close their heavy decidable goals (a symbolic run of a block, a concrete table) with one tactic,
`heavy_decide`, which has two modes, chosen by the option `proverAsm.kernelChecks`:

- development (`false`, the default): `native_decide`, which compiles the decision procedure and trusts the compiler
  (an auxiliary axiom per use, stating the evaluated fact);
- kernel (`true`): `decide +kernel`, which the kernel evaluates, with only Lean's three standard axioms.

The package sets the option in its `leanOptions`, so it is in Lake's traces: a module built in one mode never
satisfies a build in the other. `lake-build.py --kernel-checks` builds the package in kernel mode, in its own build
directory; the nightly job does, and the gate before a merge to an upstream branch. `escape-scan.py` allows
`native_decide` only in this file.
-/

public meta section

register_option proverAsm.kernelChecks : Bool := {
  defValue := false
  descr := "`heavy_decide` by `decide +kernel` (true) or by `native_decide` (false, development)"
}

open Lean Elab Tactic in
/-- Closes a decidable goal: by `decide +kernel` when `proverAsm.kernelChecks` is set, else by `native_decide`. -/
elab "heavy_decide" : tactic => do
  if proverAsm.kernelChecks.get (← getOptions) then
    evalTactic (← `(tactic| decide +kernel))
  else
    evalTactic (← `(tactic| native_decide))

end
