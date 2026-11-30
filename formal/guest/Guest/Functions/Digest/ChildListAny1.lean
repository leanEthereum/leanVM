/-
  Guest.Functions.Digest.ChildListAny1

  Windows 4 to 7 of `child_claim_list_any`'s big frame loop `child_claim_list_any_loop0`: blocks
  16 to 31, records 36 to 71, each window a kernel check of its own.
-/

module

public import Guest.Functions.Digest.ChildListDefs

namespace LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem anyWin_4 : anyWin 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_5 : anyWin 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_6 : anyWin 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_7 : anyWin 7 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
