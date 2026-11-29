/-
  Aggregation.Guest.CoreMode.Fam.TermDefs

  The dimension facts' family: a claim's low point inside its chain, by a function's dimension facts; and the
  callers' registries the facts carried down read.
-/

module

public import Aggregation.Guest.CoreMode.Fam.FamDefs
public import Aggregation.Guest.CoreMode.Fam.ParamRef
public import Aggregation.Guest.CoreMode.Gen.FnData
public import Aggregation.Guest.B1.Terminal.InterfaceP
public import Aggregation.Guest.B1.Selectors.ColumnSelector
import Aggregation.Guest.Data.Consts

/-!
# The dimension facts' family

`dimFacts`: function, base parameter, bound parameter, pairs `(k, c)`: the word at `[base]·g^k` is
`g^e`, the bound's `g^m`, `e + c ≤ m` (`FnReg.dimFacts`, each function's own
data).
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B2C (cellJ fsN)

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
