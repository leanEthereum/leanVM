/-
  LeanVM.Guest.Budget.MainExact

  `MainExactHyp`, proved: `main`'s families complete by trees exact at every node, with no hypothesis left.
-/

module

public import LeanVM.Guest.Budget.ClosedPE
public import LeanVM.Guest.B1.KeccakGkr.VkCWE

/-!
# `main` exact

`mainExactHyp`: `MainExactHyp` from `verify_keccak`'s exact form (`verify_keccak_completeAtBE_fs`) through
`mainExactHypL5_of_vk` and `mainExactHyp_of_l5`.
-/

namespace LeanVM.Guest.Budget

open LeanVM.Core
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-- **The children's loop, every node exact.** -/
theorem mainExactHypL5 {cert : String → V → ℕ} (hrf : Lift.RunsFit Deployed.fs cert) (hcons : B1.RunsConsec cert) :
    MainExactHypL5 cert :=
  mainExactHypL5_of_vk hrf hcons (B1.VerifySub.verify_keccak_completeAtBE_fs (by norm_num))

/-- **`main`'s families still open, every node exact**: `MainExactHyp`, with no hypothesis. -/
theorem mainExactHyp {cert : String → V → ℕ} (hrf : Lift.RunsFit Deployed.fs cert) (hcons : B1.RunsConsec cert) :
    MainExactHyp cert :=
  mainExactHyp_of_l5 (mainExactHypL5 hrf hcons)

end
end LeanVM.Guest.Budget
