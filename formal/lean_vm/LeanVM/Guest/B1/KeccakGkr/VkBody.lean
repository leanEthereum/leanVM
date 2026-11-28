/-
  LeanVM.Guest.B1.KeccakGkr.VkBody

  `verify_keccak`'s body is the template `vkT`, by kernel evaluation.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
import LeanVM.Compiler.KernelLit

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Core LeanVM.Guest.B1

@[expose] public section

open LeanVM.Compiler.KernelLit in
kernel_rfl vk_body : (fn% «verify_keccak»).body = vkT

end
end LeanVM.Guest.B1.VerifySub
