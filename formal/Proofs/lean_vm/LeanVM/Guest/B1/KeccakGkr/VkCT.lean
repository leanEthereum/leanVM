/-
  LeanVM.Guest.B1.KeccakGkr.VkCT

  `verify_keccak`'s body, on the layout.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCM
import LeanVM.Guest.B1.KeccakGkr.VkCT3
import LeanVM.Guest.B1.KeccakGkr.VkCT4
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# The body

`body_holds`: on the layout (`Ctx`), the callees' words in memory, the honest valuation satisfies
the whole body and returns the address of the slices' last run and the cursor past the words read;
the opening's records' size is `(pack_g·g)^5 = g^(5y)`.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {rd : Reader} {A : VkAt} {fp : ℕ}
  {fps : List ℕ} {outs : List (List E × Main.Layout)} {dems : List Main.Layout}

/-- **The body holds on the layout**, the callees' words in memory: the head and the first record
(`ct_hf`), the steps (`ct_steps`), the opening, the slices, their last challenge, the final check
and the return (`ct_rest`). -/
theorem body_holds (h : D.Ok) (hc : D.Ctx fs cert κ rd A fp fps outs dems)
    (hl : Main.MemL rd (Kid.lins (D.kidsAt fs cert A fp fps outs dems))) :
    Stmt.HoldsList (fun _ _ _ => True) rd (D.σA fs cert rd A fp outs) vkT False
        (fun r => r = D.rets cert A.curE fp) ∧
      D.σA fs cert rd A fp outs (.n v% "rounds~4") = gen ^ (5 * D.ny) := by
  obtain ⟨h12, hpad, hrun, -, -, h161, h162, h53, HF⟩ := ct_hf h hc
  refine ⟨?_, h53⟩
  have HR := ct_rest h hc h12 hpad h161
  rw [holdsList_append, holdsList_append, holdsList_append] at HR
  rw [vkT, holdsList_append, holdsList_append, holdsList_append, holdsList_append, holdsList_append]
  exact HF (ct_steps h hc hl h12 hrun h161 h162 HR)

end VkData

end
end LeanVM.Guest.B1.VerifySub
