/-
  Aggregation.Guest.Memory.GuestHints.Part2

  A kernel check of `chkH` on a range of the guest's functions.
-/

module

public import Aggregation.Guest.Memory.GuestHints.Check

namespace LeanVM.Guest.Memory

open LeanVM.Guest.Core LeanVM.Guest

@[expose] public section

theorem hintsRange_300 : RangeOk chkH 300 47 := by
  unfold RangeOk; decide +kernel

end
end LeanVM.Guest.Memory
