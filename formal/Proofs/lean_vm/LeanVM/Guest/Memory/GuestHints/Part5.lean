/-
  LeanVM.Guest.Memory.GuestHints.Part5

  A kernel check of `chkH` on a range of the guest's functions.
-/

module

public import LeanVM.Guest.Memory.GuestHints.Check
public import LeanVM.Guest.Memory.Family

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core LeanVM.Guest

@[expose] public section

set_option maxRecDepth 100000 in
theorem hintsRange_780 : RangeOk chkH 780 140 := by
  unfold RangeOk; rw [← chkH.kc_eq]; decide +kernel

end
end LeanVM.Guest.Memory
