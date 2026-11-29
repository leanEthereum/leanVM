/-
  Aggregation.Guest.CoreMode.Fn.column_selector.Data

  `column_selector`'s own routing data (`CoreMode/FnReg.lean`): its specializations' caller, whose facts are carried to them.
-/

module

public meta import Aggregation.Guest.CoreRef
public import Aggregation.Guest.Data.NameStrings
public import Aggregation.Guest.Renumber
public import Aggregation.Guest.B1.Selectors.InterfaceP

namespace LeanVM.Guest.CoreMode.Own.column_selector

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its specializations' caller**: each `column_selector__L{κ}` called by `check_opening_terminal` (`Res.callersG`). -/
def stCallers : List (FnId × FnId) :=
  (List.range 31).map fun κ ↦ (B1.Tables.lName B1.columnSelectorS κ, fn_idx% «check_opening_terminal»)

end

end LeanVM.Guest.CoreMode.Own.column_selector
