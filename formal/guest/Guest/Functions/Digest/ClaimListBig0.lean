/-
  Guest.Functions.Digest.ClaimListBig0

  Windows 0 to 3 of `claim_list_digest`'s big frame loop `claim_list_chain_loop0`: blocks 0 to 15,
  cells 0 to 135, each window a kernel check of its own (the kernel's memory is a
  declaration's).
-/

module

public import Guest.Functions.Digest.ClaimListDefs

namespace LeanVM.Guest.Functions.Digest

@[expose] public section

set_option maxRecDepth 100000 in
theorem bigWin_0 : bigWin 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bigWin_1 : bigWin 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bigWin_2 : bigWin 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem bigWin_3 : bigWin 3 = true := by decide +kernel

end
end LeanVM.Guest.Functions.Digest
