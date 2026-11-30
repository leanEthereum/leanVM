/-
  Guest.Functions.Digest.ChildListAny2

  Windows 8 to 11 of `child_claim_list_any`'s big frame loop `child_claim_list_any_loop0`: blocks
  32 to 47, records 72 to 107, each window a kernel check of its own.
-/

module

public import Guest.Functions.Digest.ChildListDefs

namespace LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem anyWin_8 : anyWin 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_9 : anyWin 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_10 : anyWin 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem anyWin_11 : anyWin 11 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
