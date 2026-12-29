/-
  LeanVM.Guest.Fast.WhirCalls.R2

  `open_stacked`'s dispatch tables at rate index 2, checked (`Fast/WhirCalls.lean`).
-/

module

public import LeanVM.Guest.Fast.WhirCalls
meta import LeanVM.Guest.PerIndex

namespace LeanVM.Guest.Fast

open LeanVM.Core LeanVM.Guest.B1.Whir

@[expose] public section

per_index callsOK (j : 2 * ligNSizes, 3 * ligNSizes) : CallsOK j := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

end
end LeanVM.Guest.Fast
