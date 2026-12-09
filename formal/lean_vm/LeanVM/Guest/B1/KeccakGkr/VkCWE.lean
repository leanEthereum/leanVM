/-
  LeanVM.Guest.B1.KeccakGkr.VkCWE

  `verify_keccak` complete, placed, within its bound, by a tree exact at every node (`VkCompleteAtBKE`).
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCW
import LeanVM.Guest.B1.KeccakGkr.VkObl
import LeanVM.Guest.B1.KeccakGkr.VkPHead
import LeanVM.Guest.B1.KeccakGkr.VkPSteps
import LeanVM.Guest.B1.KeccakGkr.VkPOpen
import LeanVM.Guest.B1.KeccakGkr.VkPSlices
import LeanVM.Guest.B1.KeccakGkr.VkPFin

/-!
# `verify_keccak`, exact

`verify_keccak_completeAtBE_fs`: `VkCompleteAtBKE` at `B2C.fs` and `vkBound`, by
`verify_keccak_completeAtBE_of` with the sections' facts (`head_ok`, `first_ok`, `steps_ok`,
`open_ok`, `slices_ok`, `fin_ok`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Guest.Core

@[expose] public section

variable {cert : FnId → V → ℕ}

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, by a tree exact at
every node.** -/
theorem verify_keccak_completeAtBE_fs {κ : ℕ} (hκ : 11 ≤ κ) :
    VkCompleteAtBKE LeanVM.Guest.B2C.fs cert κ vkBound :=
  verify_keccak_completeAtBE_of hκ fun _ h _ _ hf hm ↦
    have hd := head_ok h hf hm
    have fi := first_ok h hf hm hd
    have op := open_ok h hf hm hd fi
    have sl := slices_ok h hf hm hd op
    ⟨hd, fi, steps_ok h hf hm hd fi, op, sl, fin_ok h hf hm hd fi op sl⟩

end
end LeanVM.Guest.B1.VerifySub
