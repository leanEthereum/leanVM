/-
  Guest.Functions.Da.LevelsChk0

  `da_levels`' specialization k = 5, checked by kernel evaluation.
-/

module

public import Guest.Functions.Da.LevelsTab

namespace LeanVM.Guest.Functions.Da

@[expose] public section

set_option maxRecDepth 100000 in
theorem dl_ok5 : dlEntryOk 5 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Da
