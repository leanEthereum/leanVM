/-
  LeanVM.Guest.Fast.WhirCalls.R2

  `open_stacked`'s dispatch tables at rate index 2, checked (`Fast/WhirCalls.lean`).
-/

module

public import LeanVM.Guest.Fast.WhirCalls

namespace LeanVM.Guest.Fast

open LeanVM.Core

@[expose] public section

theorem callsOK_22 : CallsOK 22 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_23 : CallsOK 23 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_24 : CallsOK 24 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_25 : CallsOK 25 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_26 : CallsOK 26 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_27 : CallsOK 27 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_28 : CallsOK 28 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_29 : CallsOK 29 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_30 : CallsOK 30 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_31 : CallsOK 31 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_32 : CallsOK 32 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

end
end LeanVM.Guest.Fast
