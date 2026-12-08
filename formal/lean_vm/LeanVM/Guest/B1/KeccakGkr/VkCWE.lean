/-
  LeanVM.Guest.B1.KeccakGkr.VkCWE

  `verify_keccak` complete, placed, within its bound, by a tree exact at every node.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkCV
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Exact.FreeVk
import LeanVM.Guest.B1.Exact.VkExact
import LeanVM.Guest.B1.KeccakGkr.VkHolds
import LeanVM.Guest.B1.KeccakGkr.VkBody

/-!
# `verify_keccak`, exact

`kids_completeBE_fs`: `kids_completeB_fs` by trees exact at every node: the layers by `layer_completeAtFBE`, the plain
rounds and the copy loop exact for free. `verify_keccak_completeAtBE_fs'`: `verify_keccak` within `vkBound` by such a
tree (`completeAt_flatGBE`, `verify_keccak`'s paths exact by `vk_pathExact`): the statement `VkCompleteAtBKE B2C.fs
cert κ vkBound` of `B1/VerifySub/CompleteBTE.lean`, its definition unfolded.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr

@[expose] public section

namespace VkData

variable {D : VkData} {cert : FnId → V → ℕ}

/-- **`verify_keccak`'s calls, complete where it places them, within their words at `B2C.fs`, by trees exact at
every node.** -/
theorem kids_completeBE_fs (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) (B curE chiE owE ipE slE tbE stE : ℕ) :
    KidsGBT LeanVM.Guest.B2C.fs cert κ exT (D.kids LeanVM.Guest.B2C.fs B curE chiE owE ipE slE tbE stE)
      (D.kidsB LeanVM.Guest.B2C.fs 234 56 116 138 15) := by
  have hG := kidsGB_zip (kids_completeB_fs (cert := cert) h hκ B curE chiE owE ipE slE tbE stE)
  refine kidsGBT_of_zip (by simp [kids, kidsB]) fun kb hkb ht ps ↦ ?_
  have hG' := hG kb hkb ht ps
  rw [kids, kidsB, List.zip_append (by simp), List.zip_map'] at hkb
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hkb
  rcases hkb with ⟨s, hs, rfl⟩ | rfl | rfl | rfl
  · -- the layers
    have H := layer_completeAtFBE (fs := LeanVM.Guest.B2C.fs) (cert := cert) (first := firstOf s)
      (firstOf_lt s) hκ (D.layer s) (D.CL B chiE (D.lsOf LeanVM.Guest.B2C.fs ps) s) (curE + D.lcur s)
      (B + 6 + 22 * (s + 1)) tbE (st := ptr stE) (packLoop_totalLeOn_fs (firstOf_lt s))
      (remLoop_totalLeOn_fs (firstOf_lt s)) (D.layer_ok h hs) (D.CL_ok h B chiE _ (by omega))
      B2C.fs_tailKey_le
    rw [CL_bclaim] at H
    simp only [layKid, List.dropLast_concat, List.getLast?_concat, Option.getD_some]
    exact H
  · exact hG'.toFBE (.free plain4_exactFree)
  · exact hG'.toFBE (.free plain5_exactFree)
  · exact hG'.toFBE (.free vk_loop0_exactFree)

end VkData

variable {cert : FnId → V → ℕ}

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, by a tree exact at every node**:
`VkCompleteAtBKE LeanVM.Guest.B2C.fs cert κ vkBound` (`B1/VerifySub/CompleteBTE.lean`), its definition unfolded. -/
theorem verify_keccak_completeAtBE_fs' {κ : ℕ} (hκ : 11 ≤ κ) :
    ∀ (τ : ℕ) (f chis outs xs point slices : List E) (s' : Fs)
      (curE chiE owE ipE slE tbE stE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
      outs.length = keccakOutputWords → f.length = 5 → (∃ sp, (⟨f, []⟩ : Fs).Carries sp) →
      RunsTo (verifyKeccak (chis.take τ) outs) ⟨f, []⟩ xs (point, slices) s' →
      CompleteAtDTBR LeanVM.Guest.B2C.fs cert κ fn_idx% «verify_keccak»
        [(curE, xs), (chiE, chis), (owE, outs), (ipE, point), (slE, slices), (tbE, winTabWords)]
        (f ++ [ofK (Parameters.addressOfIndex curE), gen ^ τ, ofK (Parameters.addressOfIndex chiE),
          ofK (Parameters.addressOfIndex owE), ofK (Parameters.addressOfIndex ipE),
          ofK (Parameters.addressOfIndex slE), ofK (Parameters.addressOfIndex tbE),
          ofK (Parameters.addressOfIndex stE)])
        (Returns (capOf s'.perm ++ [ofK (Parameters.addressOfIndex curE) * gen ^ xs.length]))
        (fun rd t => t.Every (ExactAt coreProgram rd)) vkBound := by
  intro τ f chis outs xs point slices s' curE chiE owE ipE slE tbE stE hτ1 hτ2 hchis houts hf hc hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl⟩ := vkData_of_run hτ1 hτ2 hchis houts hf hc hrun
  refine (completeAt_flatGBE (fs := LeanVM.Guest.B2C.fs) (cert := cert) find_vk vk_loop vk_pathExact κ
    (D.lin curE chiE owE ipE slE tbE) (D.args curE chiE owE ipE slE tbE stE)
    (capOf D.sF.perm ++ [ptr curE * gen ^ D.xs.length]) (vk_body.trans vkT_pre)
    vkPre_kernel.1 vkPre_kernel.2.1 vk_noLoadIte D.sizes
    (fun fp fps ↦ D.own (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») chiE (D.lsOf LeanVM.Guest.B2C.fs fps))
    (fun fp fps ↦ own_fit h _ _ _)
    (fun fp ↦ D.kids LeanVM.Guest.B2C.fs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE chiE owE ipE
      slE tbE stE)
    (D.kidsB LeanVM.Guest.B2C.fs 234 56 116 138 15) 77582
    (fun fp ↦ kids_completeBE_fs h hκ _ curE chiE owE ipE slE tbE stE)
    (fun fp ↦ (kids_boundB _ curE chiE owE ipE slE tbE stE 234 56 116 138 15).trans (kidsB_fs_le h))
    (fun fp fps outs hlen _ hout rd _ hB hLin hto ↦
      vk_obl h curE chiE owE ipE slE tbE stE fp fps outs hlen hout rd hB hLin hto)).mono ?_ fun _ _ h ↦ h
  rw [sizes_sum]
  rfl

end
end LeanVM.Guest.B1.VerifySub
