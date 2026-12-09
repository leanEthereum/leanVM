/-
  LeanVM.Guest.B1.KeccakGkr.VkCWK

  `verify_keccak` complete, placed, within a bound, by a tree whose permutations write their sponges' words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCW
public import LeanVM.Guest.B1.KeccakGkr.VkKD

/-!
# `verify_keccak` within its words, its permutations' words the Spec's

`VkCompleteAtBKD fs cert κ Bvk`: `VkCompleteAtBKE` by trees exact at every node whose nodes' chains also write their
sponges' words (`exKT`); `VkCompleteAtBKD.toE` forgets those.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_keccak`, placed, within `Bvk` words, by a tree exact at every node whose permutations write their
sponges' words.** -/
def VkCompleteAtBKD (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv fs0 tok stream : E)
    (s' : Fs) (curE rhoE wtsE zvE slE tbE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, [(inv, dsObserve)]⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, [(inv, dsObserve)]⟩ xs (pt, slices) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (rhoE, chis.take τ ++ ((⟨S, [(inv, dsObserve)]⟩ : Fs).squeezeN 1).1),
        (wtsE, cs ++ es), (zvE, pt), (slE, slices), (tbE, winTabWords)]
      [fs0, ptr curE, gen ^ τ, ptr rhoE, ptr wtsE, inv, outv, ptr zvE, ptr slE, ptr tbE, stream]
      (Returns [tok, ptr curE * gen ^ xs.length]) exKT Bvk

/-- The trees exact at every node. -/
theorem VkCompleteAtBKD.toE {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ Bvk : ℕ} (h : VkCompleteAtBKD fs cert κ Bvk) :
    VkCompleteAtBKE fs cert κ Bvk :=
  fun τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE h1 h2 h3 h4 h5 h6 h7 ↦
    (h τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE h1 h2 h3 h4 h5 h6
      h7).mono le_rfl fun _ _ ht ↦ ht.1

end
end LeanVM.Guest.B1.VerifySub
