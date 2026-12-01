/-
  LeanVM.Guest.ExecHeapCheck.Part4

  A kernel check of `chkX` on a range of the guest's functions.
-/

module

public import LeanVM.Guest.ExecHeapCheck.Check

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Guest.Memory

@[expose] public section

theorem execRange_560 : RangeOk chkX 560 220 := by
  unfold RangeOk; decide +kernel

end
end LeanVM.Guest
