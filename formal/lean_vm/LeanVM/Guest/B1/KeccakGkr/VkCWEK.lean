/-
  LeanVM.Guest.B1.KeccakGkr.VkCWEK

  `verify_keccak` complete, placed, within its bound, by a tree exact at every node whose permutations write their
  sponges' words (`VkCompleteAtBKD`).
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkKidsK
import LeanVM.Guest.B1.KeccakGkr.PlainK
import LeanVM.Guest.B1.KeccakGkr.OpenLoopK
import LeanVM.Guest.B1.KeccakGkr.LayerPlacedK
import LeanVM.Guest.B1.KeccakGkr.VkPHead
import LeanVM.Guest.B1.KeccakGkr.VkPSteps
import LeanVM.Guest.B1.KeccakGkr.VkPOpen
import LeanVM.Guest.B1.KeccakGkr.VkPSlices
import LeanVM.Guest.B1.KeccakGkr.VkPFin
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`, its permutations' words the Spec's

`verify_keccak_completeAtBKD_fs`: `VkCompleteAtBKD` at `B2C.fs` and `vkBound`, by
`verify_keccak_completeAtBKD_of` with the sections' facts (`head_ok`, `first_ok`, `steps_ok`, `open_ok`,
`slices_ok`, `fin_ok`) and the callees by `kids_completeK`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Guest.Core

@[expose] public section

variable {cert : FnId → V → ℕ}

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, by a tree exact at every node
whose permutations write their sponges' words.** -/
theorem verify_keccak_completeAtBKD_fs {κ : ℕ} (hκ : 11 ≤ κ) :
    VkCompleteAtBKD LeanVM.Guest.B2C.fs cert κ vkBound :=
  verify_keccak_completeAtBKD_of
    (fun _ h _ _ hf hm ↦
      have hd := head_ok h hf hm
      have fi := first_ok h hf hm hd
      have op := open_ok h hf hm hd fi
      have sl := slices_ok h hf hm hd op
      ⟨hd, fi, steps_ok h hf hm hd fi, op, sl, fin_ok h hf hm hd fi op sl⟩)
    fun D h _ curE rhoE wtsE zvE slE tbE stream ↦
      kids_completeK (by intro _ hf _ hk; exact layer_completeAtFBK hf hk)
        (by intro _ h _ hT; exact plain4_completeK h hT) (by intro _ h _ hT; exact plain6_completeK h hT)
        (by intro _ h _ hC; exact loop0_completeK h hC) h hκ
        (fun first hf ↦ (packLoop_totalLeOn_fs _ (by interval_cases first <;> simp [packLoopName])).1)
        (fun first hf ↦ (remLoop_totalLeOn_fs _ (by interval_cases first <;> simp [remLoopName])).1)
        vkLoop_totalLeOn_fs plain4_totalLe_fs plain6_totalLe_fs LeanVM.Guest.B2C.fs_tailKey_le _ curE rhoE wtsE
        zvE slE tbE stream

end
end LeanVM.Guest.B1.VerifySub
