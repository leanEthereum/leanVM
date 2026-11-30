/-
  Guest.Functions.Whir.TableKeysLr

  Every entry of `lrTable` is named by its numbers, by the kernel.
-/

module

public import Guest.Functions.Common.Spec
public import Guest.Functions.Whir.HelperTables
public import Guest.Functions.Whir.HelperT

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

/-- An `lrTable` entry's numbers: columns, high part's length and bits. -/
def lrKey (x : ℕ × ℕ × ℕ × FnId × FnId) : List ℕ := [x.1, x.2.1, x.2.2.1]

set_option maxRecDepth 100000 in
theorem lr_names : ∀ e ∈ lrTable, lrKey e.2 ∈ levelResidualS.map (·.1) ∧
    e.1 = specId levelResidualS (lrKey e.2) := by
  decide +kernel

end
end LeanVM.Guest.Functions.Whir
