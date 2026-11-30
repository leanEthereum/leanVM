/-
  Guest.Functions.Digest.ChildListAny3

  Windows 12 to 15 of `child_claim_list_any`'s big frame loop `child_claim_list_any_loop0`: blocks
  48 to 63, records 108 to 135, each window a kernel check of its own.
-/

module

public import Guest.Functions.Digest.ChildListDefs

namespace LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem anyWin_12 : anyWin 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_13 : anyWin 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_14 : anyWin 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_15 : anyWin 15 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
