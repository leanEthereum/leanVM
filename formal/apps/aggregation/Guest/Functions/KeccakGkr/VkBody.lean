/-
  Guest.Functions.KeccakGkr.VkBody

  `verify_keccak`'s body is the template `vkT`, by kernel evaluation.
-/

module

public import Guest.Functions.KeccakGkr.VkT
import Guest.KernelLit

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Guest.Core LeanVM.Guest.Functions

@[expose] public section

open LeanVM.Guest.KernelLit in
kernel_rfl vk_body : (fn% «verify_keccak»).body = vkT

end
end LeanVM.Guest.Functions.VerifySub
