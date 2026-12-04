/-
  Guest.CoreMode.Fam.TermDefs

  The dimension facts' family: a claim's low point inside its chain, by a function's dimension facts; and the
  callers' registries the facts carried down read.
-/

module

public import Guest.CoreMode.Fam.FamDefs
public import Guest.CoreMode.Fam.ParamRef
public import Guest.CoreMode.Gen.FnData
public import Guest.Functions.Terminal.InterfaceP
public import Guest.Functions.Selectors.ColumnSelector
import Guest.Data.Consts

/-!
# The dimension facts' family

`dimFacts`: function, base parameter, bound parameter, pairs `(k, c)`: the word at `[base]·g^k` is
`g^e`, the bound's `g^m`, `e + c ≤ m` (`FnReg.dimFacts`, each function's own
data).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.BytecodeLevel (cellJ fsN)

@[expose] public section

/-! ## The claims' low dimensions -/

/-- **Dimension facts at listed parameters**: function, base parameter, bound parameter, pairs; each function's own
(`FnReg.dimFacts`). -/
abbrev dimFacts : List (FnId × ℕ × ℕ × List (ℕ × ℕ)) := CoreMode.FnReg.dimFacts

/-! ## The callers -/

/-- **The callees whose facts are carried and their callers** (`Res.callersG`), each callee's own
(`FnReg.stCallers`). -/
abbrev termCallers : List (FnId × FnId) := CoreMode.FnReg.stCallers

/-- **The callees whose facts are carried and their callers** (`Res.callersM`), each callee's own
(`FnReg.glCallers`). -/
abbrev glCallers : List (FnId × List FnId) := CoreMode.FnReg.glCallers

end

end LeanVM.Guest.Res
