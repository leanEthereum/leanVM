/-
  LeanVM.Guest.CoreMode.Fam.ParamRef

  `param% f p`: the cell of guest function `f`'s parameter named `p`, as a literal.
-/

module

public meta import Lean.Elab.Term

/-!
# Parameters by name

`guest_fn` writes each guest function's one-cell parameters with their cells, by snake-case name
(`f.paramCells`, `Dsl/Notation.lean`). `param% f "p"` elaborates to the cell of the parameter named `p`
of the guest function of core name `f` (`LeanVM.Guest.Program.«fCamel»`, its Lean name), so the position
of `p`'s value among the core function's parameters (`V.param`). A table keyed by parameter position
reads by name, and a parameter added before `p` reaches it by the guest alone. A module citing `f`
imports the guest's file defining it, privately.
-/

public meta section

namespace LeanVM.Guest.CoreMode.Fam.ParamRef

open Lean Elab Term

/-- The Lean name a core name derives from (`Dsl.snakeName` reversed): `verify_merkle_cap` is
`verifyMerkleCap`. -/
def camelName (s : String) : String :=
  match s.splitOn "_" with
  | [] => s
  | w :: ws => String.join (w :: ws.map String.capitalize)

/-- The elements of a list literal. -/
partial def listElems (e : Expr) : List Expr :=
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => h :: listElems t
  | _ => []

/-- A pair literal's components. -/
def pairOf (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``Prod.mk, #[_, _, a, b]) => some (a, b)
  | _ => none

/-- A string literal's value. -/
def strOf (e : Expr) : Option String :=
  match e with
  | .lit (.strVal s) => some s
  | _ => none

/-- A numeral's value. -/
def natOf (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg!.rawNatLit? else e.rawNatLit?

/-- `param% f "p"`: the cell of the one-cell parameter `p` of the guest function of core name `f`. -/
elab:max "param% " f:ident p:str : term => do
  let n := `LeanVM.Guest.Program ++ Name.mkSimple (camelName f.getId.toString) ++ `paramCells
  -- The guest is imported privately: look it up outside the exported view, and insert only a literal.
  let some (.defnInfo d) := ((← getEnv).setExporting false).find? n
    | throwErrorAt f "no guest function {f.getId} ({n}): import the guest's file defining it"
  for e in listElems d.value do
    if let some (s, c) := pairOf e then
      if strOf s == some p.getString then
        let some k := natOf c | throwErrorAt p "{n}: the cell of {p.getString} is not a numeral"
        return mkNatLit k
  throwErrorAt p "{f.getId} has no one-cell parameter {p.getString} at a numeral cell"

end LeanVM.Guest.CoreMode.Fam.ParamRef
