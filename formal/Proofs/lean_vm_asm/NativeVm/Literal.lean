module

public meta import Lean.Elab.SyntheticMVars

/-!
# A named size as a numeral

`omega` and the symbolic executor read the size of a structure or the offset of a field as a numeral. `lit% busBytes` is
the numeral that `busBytes` evaluates to, so a statement names the size and does not retype its value.
-/

open Lean Meta Elab Term

/-- `lit% e`: the numeral that `e : Nat` evaluates to. -/
syntax:max (name := natLiteral) "lit% " term:max : term

@[term_elab natLiteral] public meta def elabNatLiteral : TermElab := fun stx type? ↦ do
  let value ← withoutExporting do
    let e ← withSynthesize <| elabTermEnsuringType stx[1] (mkConst ``Nat)
    ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e))
  let .lit (.natVal n) := value | throwErrorAt stx[1] "not a closed natural number"
  elabTerm (Syntax.mkNumLit (toString n)) type?
