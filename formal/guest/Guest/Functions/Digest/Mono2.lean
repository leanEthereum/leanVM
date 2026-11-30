/-
  Guest.Functions.Digest.Mono2

  Windows 8 to 11 of `child_claim_list_mono`'s big frame loop `child_claim_list_mono_loop0`: blocks
  32 to 47, claims 72 to 107, each window a kernel check of its own.
-/

module

public import Guest.Functions.Digest.MonoDefs

namespace LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem monoWin_8 : monoWinOk 8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_9 : monoWinOk 9 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_10 : monoWinOk 10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem monoWin_11 : monoWinOk 11 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
