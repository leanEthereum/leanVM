/-
  LeanVM.Guest.Fast.WhirCalls.R3

  `open_stacked`'s dispatch tables at rate index 3, checked (`Fast/WhirCalls.lean`).
-/

module

public import LeanVM.Guest.Fast.WhirCalls

namespace LeanVM.Guest.Fast

open LeanVM.Core

@[expose] public section

theorem callsOK_33 : CallsOK 33 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_34 : CallsOK 34 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_35 : CallsOK 35 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_36 : CallsOK 36 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_37 : CallsOK 37 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_38 : CallsOK 38 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_39 : CallsOK 39 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_40 : CallsOK 40 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_41 : CallsOK 41 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_42 : CallsOK 42 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

theorem callsOK_43 : CallsOK 43 := CallsOKN.ok (by unfold CallsOKN; decide +kernel)

end
end LeanVM.Guest.Fast
