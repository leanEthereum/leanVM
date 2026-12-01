/-
  LeanVM.Guest.ExecHeapCheck.Part6

  A kernel check of `chkX` on a range of the guest's functions.
-/

module

public import LeanVM.Guest.ExecHeapCheck.Check

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Guest.Memory

@[expose] public section

theorem execRange_920 : RangeOk chkX 920 (core_count% - 920) := by
  unfold RangeOk; decide +kernel

end
end LeanVM.Guest
