/-
  Guest.CompletenessBounds.MainExact

  `MainExactHyp`, proved: `main`'s families complete by trees exact at every node, with no hypothesis left.
-/

module

public import Guest.CompletenessBounds.ClosedPE
public import Guest.Functions.KeccakGkr.VkCWE

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from `verify_keccak`'s exact form (`verify_keccak_completeAtBE_fs`) through
`mainExactHypL5_of_vk` and `mainExactHyp_of_l5`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Guest.Functions.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **The children's loop, every node exact.** -/
theorem mainExactHypL5 : MainExactHypL5 :=
  mainExactHypL5_of_vk (Functions.VerifySub.verify_keccak_completeAtBE_fs (by norm_num))

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, with no hypothesis. -/
theorem mainExactHyp : MainExactHyp := mainExactHyp_of_l5 mainExactHypL5

end
end LeanVM.Guest.Budget
