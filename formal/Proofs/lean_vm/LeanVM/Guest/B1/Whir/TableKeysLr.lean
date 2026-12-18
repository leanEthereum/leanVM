/-
  LeanVM.Guest.B1.Whir.TableKeysLr

  Every entry of `lrTable` is named by its numbers, by the kernel.
-/

module

public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.B1.Whir.HelperTables

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core

@[expose] public section

/-- An `lrTable` entry's numbers: its columns. -/
def lrKey (x : ℕ × FnId × FnId) : List ℕ := [x.1]

theorem lr_names : ∀ e ∈ lrTable, lrKey e.2 ∈ levelResidualS.map (·.1) ∧
    e.1 = specId levelResidualS (lrKey e.2) := by
  decide +kernel

end
end LeanVM.Guest.B1.Whir
