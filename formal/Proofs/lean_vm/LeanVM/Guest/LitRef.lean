/-
  LeanVM.Guest.LitRef

  `lit% t`: the value of the closed term `t`, a definition or an expression of definitions, as one
  literal.
-/

module

public meta import Lean.Elab.SyntheticMVars

/-!
# A definition's literal

A size one function's proofs own and another's restate (`B1.expTabN`, `exponent_tables`' table's size)
is defined once, and the restating sites write `lit% c`: it elaborates to the literal the definition
evaluates to, so a proof reads exactly as with a hand copy, and a change to the definition reaches
every site by itself. A size that is an expression of definitions is written likewise, in
parentheses (`lit% (Tables.nPooled - Tables.nBusClaims)`).
-/

public meta section

namespace LeanVM.Guest.LitRef

open Lean Elab Term Meta

/-- `lit% t`: the natural number the closed term `t` evaluates to, as a literal. The definitions it
names are unfolded, the bodies of privately imported ones too. Nothing trusts the evaluation: the
term it leaves is the literal, as if written by hand, and the kernel checks every proof that reads
it as such. The statement (`Spec/`, `Security/`, `Bridge/`) uses no `lit%`. -/
elab:max "lit% " t:term:max : term => do
  let v ← withoutExporting do
    let e ← instantiateMVars (← elabTermAndSynthesize t (mkConst ``Nat))
    if e.hasFVar || e.hasExprMVar then throwErrorAt t "lit%: not a closed term"
    return (← whnf e).rawNatLit?
  let some v := v | throwErrorAt t "lit%: not a numeral expression"
  return mkNatLit v

end LeanVM.Guest.LitRef
