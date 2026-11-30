/-
  Guest.Functions.Digest.Mono1

  Windows 4 to 7 of `child_claim_list_mono`'s big frame loop `child_claim_list_mono_loop0`: blocks
  16 to 31, claims 36 to 71, each window a kernel check of its own.
-/

module

public import Guest.Functions.Digest.MonoDefs

namespace LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem monoWin_4 : monoWinOk 4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_5 : monoWinOk 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_6 : monoWinOk 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_7 : monoWinOk 7 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
