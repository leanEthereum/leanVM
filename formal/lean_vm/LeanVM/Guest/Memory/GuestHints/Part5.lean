/-
  LeanVM.Guest.Memory.GuestHints.Part5

  A kernel check of `chkH` on a range of the guest's functions.
-/

module

public import LeanVM.Guest.Memory.GuestHints.Check

namespace LeanVM.Guest.Memory

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest

@[expose] public section

theorem hintsRange_780 : RangeOk chkH 780 140 := by
  unfold RangeOk; decide +kernel

end
end LeanVM.Guest.Memory
