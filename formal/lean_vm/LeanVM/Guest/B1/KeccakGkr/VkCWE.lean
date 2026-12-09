/-
  LeanVM.Guest.B1.KeccakGkr.VkCWE

  `verify_keccak` complete, placed, within its bound, by a tree exact at every node (`VkCompleteAtBKE`).
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCW
import LeanVM.Guest.B1.KeccakGkr.VkCWEK

/-!
# `verify_keccak`, exact

`verify_keccak_completeAtBE_fs`: `VkCompleteAtBKE` at `B2C.fs` and `vkBound`, from
`verify_keccak_completeAtBKD_fs` (`VkCompleteAtBKD.toE`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Guest.Core

@[expose] public section

variable {cert : FnId → V → ℕ}

/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, by a tree exact at
every node.** -/
theorem verify_keccak_completeAtBE_fs {κ : ℕ} (hκ : 11 ≤ κ) :
    VkCompleteAtBKE LeanVM.Guest.B2C.fs cert κ vkBound :=
  (verify_keccak_completeAtBKD_fs hκ).toE

end
end LeanVM.Guest.B1.VerifySub
