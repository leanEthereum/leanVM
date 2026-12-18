/-
  LeanVM.Guest.B1.Da.LevelsChk0

  `da_levels`' specialization k = 5, checked by kernel evaluation.
-/

module

public import LeanVM.Guest.B1.Da.LevelsTab

namespace LeanVM.Guest.B1.Da

open LeanVM.Core

@[expose] public section

theorem dl_ok5 : dlEntryOk 5 = true := by decide +kernel

end
end LeanVM.Guest.B1.Da
