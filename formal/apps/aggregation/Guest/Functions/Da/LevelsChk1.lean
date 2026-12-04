/-
  Guest.Functions.Da.LevelsChk1

  `da_levels`' specializations k = 7, checked by kernel evaluation.
-/

module

public import Guest.Functions.Da.LevelsTab

namespace LeanVM.Guest.Functions.Da

@[expose] public section

set_option maxRecDepth 100000 in
theorem dl_ok7 : dlEntryOk 7 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Da
