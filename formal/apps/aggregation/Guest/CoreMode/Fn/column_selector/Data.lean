/-
  Guest.CoreMode.Fn.column_selector.Data

  `column_selector`'s own routing data (`CoreMode/FnReg.lean`): its specializations' caller, whose facts are carried to them.
-/

module

public meta import Guest.CoreRef
public import Guest.Data.NameStrings
public import Guest.Renumber
public import Guest.Functions.Selectors.InterfaceP

namespace LeanVM.Guest.CoreMode.Own.column_selector

open LeanVM.Guest LeanVM.Guest.Core

@[expose] public section

/-- **Its specializations' caller**: each `column_selector__L{κ}` called by `check_opening_terminal` (`Res.callersG`). -/
def stCallers : List (FnId × FnId) :=
  (List.range 31).map fun κ ↦ (Functions.Tables.lName Functions.columnSelectorS κ, fn_idx% «check_opening_terminal»)

end

end LeanVM.Guest.CoreMode.Own.column_selector
