/-
  Guest.Functions.KeccakGkr.VkCW

  `verify_keccak` complete, placed, within a bound.
-/

module

public import Guest.Functions.KeccakGkr.VkCV
public import Guest.Functions.KeccakGkr.VkKidsBW
public import Guest.Data.NameStrings

/-!
# `verify_keccak` within its words

`VkCompleteAtBK fs cert κ Bvk`: `verify_keccak`'s completeness (`VkCV`) by trees of at most `Bvk` words.
At the deployed frame sizes `BytecodeLevel.fs` the bound is
`vkBound = BytecodeLevel.fs fn_idx% «verify_keccak» + 440 + 52659`: the frame, the seven buffers (`τ + 412`
words, `τ ≤ 28`) and the callees (`kidsB_fs_le`), by `completeAt_flatGB` on the same
obligations as the unbounded form (`vk_obl`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Memory LeanVM.Guest.Functions.ForwardEval
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters
open LeanVM.Protocol.KeccakGkr

@[expose] public section

/-- **`verify_keccak`, placed, within `Bvk` words.** -/
def VkCompleteAtBK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (f chis outs xs op point slices : List E) (word : E) (s' : Fs)
    (curE chiE olE zvE slE tbE stE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length → outs.length = 25 →
    f.length = 5 → (∃ sp, (⟨f, []⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) outs) ⟨f, []⟩ xs ([⟨qkeccak, op, word⟩], point, slices) s' →
    CompleteAtB fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (chiE, chis), (olE, outs), (zvE, op), (zvE + qkeccakVarsCap, point),
        (slE, slices), (tbE, winTabWords)]
      (f ++ [ofK (Common.Parameters.addressOfIndex curE), gen ^ τ, ofK (Common.Parameters.addressOfIndex chiE),
        ofK (Common.Parameters.addressOfIndex olE), ofK (Common.Parameters.addressOfIndex zvE),
        ofK (Common.Parameters.addressOfIndex slE), ofK (Common.Parameters.addressOfIndex tbE),
        ofK (Common.Parameters.addressOfIndex stE)])
      (Returns (capOf s'.perm ++ [ofK (Common.Parameters.addressOfIndex curE) * gen ^ xs.length, word]))
      Bvk

/-- `verify_keccak`'s words at `BytecodeLevel.fs`. -/
noncomputable def vkBound : ℕ := LeanVM.Guest.BytecodeLevel.fs fn_idx% «verify_keccak» + 440 + 52659

theorem VkData.sizes_sum {D : VkData} (h : D.Ok) : D.sizes.sum = D.τ + 412 := by
  have := h.1
  simp [VkData.sizes]
  omega

variable {cert : FnId → V → ℕ}

open VkData in
set_option maxRecDepth 20000 in

end
end LeanVM.Guest.Functions.VerifySub
