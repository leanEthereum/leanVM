/-
  Guest.Functions.Digest.Mono3

  Windows 12 to 15 of `child_claim_list_mono`'s big frame loop `child_claim_list_mono_loop0`: blocks
  48 to 63, claims 108 to 135, each window a kernel check of its own.
-/

module

public import Guest.Functions.Digest.MonoDefs

namespace LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem monoWin_12 : monoWinOk 12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_13 : monoWinOk 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_14 : monoWinOk 14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_15 : monoWinOk 15 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
