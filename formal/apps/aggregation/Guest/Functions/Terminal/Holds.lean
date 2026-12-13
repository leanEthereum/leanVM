/-
  Guest.Functions.Terminal.Holds

  **`check_opening_terminal` is sound**.
-/

module

import Guest.Functions.Terminal.HoldsOf
import Guest.Functions.Ring.Weight
import Guest.Functions.Eq.EqPrefix
public import Guest.Functions.Terminal.Interface
public import Guest.Functions.Selectors.Interface

/-!
# `check_opening_terminal`, with its callees

`check_opening_terminal_holds_of` (`Terminal/HoldsOf`) with the callees' meanings:
`eq_prefix_chain_holds` and `ring_switch_weight_holds`. The selectors' functions are
`column_selector_Spec` and `selector_tables_Spec` are hypotheses.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Functions

@[expose] public section

/-- **`check_opening_terminal` is sound**, given the selectors, on a memory image of at most
`2^32` words, through any reader of it. -/
theorem check_opening_terminal_holds (hcs : Tables.column_selector_Spec)
    (hst : Tables.selector_tables_Spec) {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) (rd : Reader)
    (hrd : rd = Lm.read) : check_opening_terminal_Spec rd :=
  check_opening_terminal_holds_of eq_prefix_chain_holds ring_switch_weight_holds
    hcs hst hμ Lm rd hrd

end
end LeanVM.Guest.Functions.VerifySub
