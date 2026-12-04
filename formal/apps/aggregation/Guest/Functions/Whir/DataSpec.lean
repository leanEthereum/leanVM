/-
  Guest.Functions.Whir.DataSpec

  What the kernel checks of each size's core IR: `open_stacked__L{m}` is the template at the
  size's configuration.
-/

module

public import Guest.Functions.Whir.DataSpecP
public import Guest.CoreData
public import Guest.Functions.Common.Find

/-!
# The sizes' core IR, as the templates

`FnIs` and `OsData m` are `Whir/DataSpecP.lean`'s statements for the guest's `coreProgram`;
`Whir/DataAll.lean` and `Whir/HelperAll.lean` give them from the per-function data, each function
found by its position (`coreProgram_find?_at`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Core LeanVM.Guest

@[expose] public section

/-- The core IR holds the function `name` with the parameters `ps` and the body `body`. -/
abbrev FnIs (name : FnId) (ps : List V) (body : List Stmt) : Prop := FnIsP coreProgram name ps body

/-- **Size `m`'s core IR is its template.** -/
def OsData (m : Nat) : Prop :=
  FnIs (openStackedName m) (osParams 11) (osBody (osCfg m))

end
end LeanVM.Guest.Functions.Whir
