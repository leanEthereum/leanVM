/-
  Aggregation.Guest.B1.Whir.TableKeysLq

  Every entry of `lqTable` is named by its numbers, by the kernel.
-/

module

public import Aggregation.Guest.B1.Common.Spec
public import Aggregation.Guest.B1.Whir.HelperTables
public import Aggregation.Guest.B1.Whir.HelperT

namespace LeanVM.Guest.B1.Whir

@[expose] public section

/-- An `lqTable` entry's numbers. -/
def lqKey (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  [x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2]

set_option maxRecDepth 100000 in
/-- Every entry of `lqTable` is the specialization of its numbers. -/
theorem lq_names : ∀ e ∈ lqTable, lqKey e.2 ∈ levelQueriesS.map (·.1) ∧
    e.1 = specId levelQueriesS (lqKey e.2) := by
  decide +kernel

end
end LeanVM.Guest.B1.Whir
