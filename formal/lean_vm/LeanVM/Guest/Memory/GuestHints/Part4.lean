/-
  LeanVM.Guest.Memory.GuestHints.Part4

  A kernel check of `chkH` on a range of the guest's functions.
-/

module

public import LeanVM.Guest.Memory.GuestHints.Check

namespace LeanVM.Guest.Memory

open LeanVM.Core LeanVM.Core.Memory LeanVM.Guest

@[expose] public section

theorem hintsRange_560 : RangeOk chkH 560 220 := by
  unfold RangeOk; decide +kernel

end
end LeanVM.Guest.Memory
