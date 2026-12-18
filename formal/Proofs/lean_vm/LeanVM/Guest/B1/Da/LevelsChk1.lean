/-
  LeanVM.Guest.B1.Da.LevelsChk1

  `da_levels`' specializations k = 7, checked by kernel evaluation.
-/

module

public import LeanVM.Guest.B1.Da.LevelsTab

namespace LeanVM.Guest.B1.Da

open LeanVM.Core

@[expose] public section

theorem dl_ok7 : dlEntryOk 7 = true := by decide +kernel

end
end LeanVM.Guest.B1.Da
