/-
  Guest.Functions.Tables.VerifyTablesComplete.Flat

  `verify_tables`' body as the forward evaluator walks it: each top-level `ite`'s two branches in
  order, and each `assertNe` whose inverse a hint defined as the product it checks.
-/

module

public import Guest.Functions.Tables.VerifyTables.Base
public import Guest.Functions.ForwardEval.Canon
public import Guest.Functions.ForwardEval.FlatIte

/-!
# The evaluation list

`flatIte`: a block with each top-level `ite`'s branches in order (both are numbered in order, so
the evaluator defines each branch's values; only the taken branch must hold). `fixNe`: an
`assertNe x i p` after a hint `i = 1/x` defines `p` as `x·i`, the product it checks (the evaluator
defines `i` and `p` together otherwise). `vtEvL`: `verify_tables`' body so; `vt_chk`: the checker
accepts it from its `21` parameters.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

/-- **`verify_tables`' evaluation list.** -/
noncomputable def vtEvL : List Stmt := (flatIte vtPre).map fixNe

theorem vt_chk : chk 21 vtEvL = some 5672 := by decide +kernel

end
end LeanVM.Guest.Functions.Tables
