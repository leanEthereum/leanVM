/-
  Aggregation.Guest.B1.Whir.TableKeysLp

  Every entry of `lpTable` is the specialization of its numbers, by the kernel.
-/

module

public import Aggregation.Guest.B1.Common.Spec
public import Aggregation.Guest.B1.Whir.HelperTables
public import Aggregation.Guest.B1.Whir.HelperT

namespace LeanVM.Guest.B1.Whir

@[expose] public section

/-- An `lpTable` entry's numbers: depth, cap depth. -/
def lpKey (x : FnId × ℕ × ℕ) : List ℕ := [x.2.1, x.2.2]

set_option maxRecDepth 100000 in
theorem lp_names : ∀ e ∈ lpTable, lpKey e.2 ∈ levelPositionsS.map (·.1) ∧
    e.1 = specId levelPositionsS (lpKey e.2) := by
  decide +kernel

end
end LeanVM.Guest.B1.Whir
