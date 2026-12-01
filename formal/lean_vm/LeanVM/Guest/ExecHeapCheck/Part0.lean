/-
  LeanVM.Guest.ExecHeapCheck.Part0

  A kernel check of `chkX` on a range of the guest's functions.
-/

module

public import LeanVM.Guest.ExecHeapCheck.Check

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Guest.Memory

@[expose] public section

theorem execRange_0 : RangeOk chkX 0 36 := by
  unfold RangeOk; decide +kernel

end
end LeanVM.Guest
