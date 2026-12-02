/-
  Guest.Functions.Tables.VerifyTablesComplete.Glue

  `verify_tables`' relation from its statements one by one: each atom, call and dispatch, and
  each `ite` by its taken branch.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.Flat

/-!
# From statements to the relation

`VSH C rd σ s`: the statement holds, its continuation aside; an `ite` by its taken branch, every
statement of which is straight (`iteOk`, checked of `vtPre` by the kernel: `vt_iteOk`).
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

theorem vt_iteOk : vtPre.all iteOk = true := by decide +kernel

end
end LeanVM.Guest.Functions.Tables
