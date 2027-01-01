/-
  LeanVM.Guest.B1.KeccakGkr.VkHoldsOf

  `verify_keccak`'s core IR computes its meaning where `keccak_layer` has its own: the sections of
  `vkT`, composed by `vk_runsTo`.
-/

module

import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkChain
import LeanVM.Guest.B1.KeccakGkr.VkFirst
import LeanVM.Guest.B1.KeccakGkr.VkOpen
import LeanVM.Guest.B1.KeccakGkr.OpenLoop
import LeanVM.Guest.B1.KeccakGkr.VkWin
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.VkIn
import LeanVM.Guest.B1.KeccakGkr.VkHead
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.Common.Find
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Core.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Tables.Perms
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

/-!
# `verify_keccak`, assembled

The body is `vkT` (`vk_body`); its sections (`vkHeadT_holds`, `vkFirstT_holds`, `vkStepsT_holds`,
`vkOpenT_holds`, `slicesT_holds`, `vkFinT_holds`) give the sponge runs, the reads and the check,
`vk_check` the check as `verifyKeccak` states it, and `vk_runsTo` composes them into
`verifyKeccak`'s run.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Finset

@[expose] public section

theorem find_vk : coreProgram.find? fn_idx% «verify_keccak» = some fn% «verify_keccak» :=
  coreProgram_find?_at (j := idx% «verify_keccak») rfl

/-- **`verify_keccak`** on a reader where `keccak_layer` has its meaning. -/
theorem verify_keccak_holds_of (rd : Reader) (hK : keccak_layer_Spec rd) :
    verify_keccak_Spec rd := by
  intro args rets hrel
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem find_vk args rets).mp hrel
  rw [show (fn% «verify_keccak»).params = (List.range 10).map V.n from rfl] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append] at hpar
  subst hpar
  simp only [MeaningVerifyKeccak]
  intro S ht τ chis cs es hτ1 hτ2 htg hchiL hchi hcsL hcs hesL hes
  rw [show Fn.body fn% «verify_keccak» = vkT from vk_body, vkT, holdsList_append, holdsList_append,
      holdsList_append, holdsList_append, holdsList_append, holdsList_append] at hb
  -- the head
  obtain ⟨h12, -, h28, h42, h57, hpad, hsq, hrun67, l68, ⟨l81, p81⟩, hb⟩ :=
    vkHeadT_holds ht hτ1 hτ2 htg hb
  have hseg : LoadHolds rd (σ (.n v% "rho")) τ (σ (.n v% "seg_r")) := by
    rw [h57, loadHolds_mul_gen_pow, Nat.add_zero] at l68; exact l68
  -- the first claim
  obtain ⟨hcr1, h161, h162, hb⟩ := vkFirstT_holds hτ1 hchiL hchi hseg l68 hcsL hcs hb
  have hpt0 : (keccakFirstClaim (chis.take τ) [σ (.n v% "seg_r")] (keccakOutputWeights cs, σ (.n v% "out_value"))
      (σ (.n v% "committed"))).point.getD (τ - 4) 0 = σ (.n v% "seg_r") := by
    have hl : ((chis.take τ).drop 4).length = τ - 4 := by simp; omega
    simp only [keccakFirstClaim]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
    simp [hl]
  have hg0 : σ (.n v% "seg_w[0]") = (eqKernel [σ (.n v% "seg_r")]).getD 0 0 := by
    rw [h161, LeanVM.Protocol.KeccakGkr.eqKernel_getD]; simp [LeanVM.Protocol.KeccakGkr.eqAt]
  have hg1 : σ (.n v% "seg_w[1]") = (eqKernel [σ (.n v% "seg_r")]).getD 1 0 := by
    rw [h162, LeanVM.Protocol.KeccakGkr.eqKernel_getD]; simp [LeanVM.Protocol.KeccakGkr.eqAt]
  rw [← hpt0] at hg0 hg1
  -- the layers
  have hw0 : ∀ i < 7, (keccakFirstClaim (chis.take τ) [σ (.n v% "seg_r")]
      (keccakOutputWeights cs, σ (.n v% "out_value"))
      (σ (.n v% "committed"))).weights.getD (2 ^ i - 1) 0 = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1) := by
    intro i hi
    have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [keccakFirstClaim]
    exact flip0_eq cs (by omega)
  obtain ⟨xsL, c', S2, hxsL, hrunL, ht643, hcr', h644, hb⟩ :=
    vkStepsT_holds hrun67 hτ1 hτ2 h12 h28 h42 hcr1 hg0 hg1 hcsL hcs hw0 p81 hK hb
  -- the opening's sumcheck
  obtain ⟨S3, ms, pt, s4, hsqg, hmsL, hmsR, hP, hptR, hpe4, ht712, h713, h708, l3, l4, h695, hb⟩ :=
    vkOpenT_holds ht643 hτ1 hτ2 h12 htg hpad hchiL hchi hcr' hb
  have hptL : pt.length = τ + qkeccakSlotBits := by
    have := plainRun_length ms (c'.value + σ (.n v% "gamma") *
        (σ (.n v% "committed") + σ (.n v% "gamma") * σ (.n v% "in_value")))
      ⟨S3, []⟩
    rw [hP, hmsL] at this; exact this
  -- the slices
  have hs4 : s4 = ⟨s4.state, []⟩ := Fs.eq_of_pend hpe4
  obtain ⟨hslR, hslL, hpend, hrunS, hb⟩ := slicesT_holds (cur := .n v% "slot_cursor") (dst := .n v% "slices")
    (ptr := .n v% "slot_fs") (b := v% "slice") ht712.ptrOf hb
  -- the ring switch's first challenge
  obtain ⟨hch, hb⟩ := (holds_challengeT _ _ _ _ _).1 hb
  have hmf : σ (.n (slP v% "slice" 15 + 14)) = _ := Tables.runOf_challenge hrunS hch
  set slices := (List.range 64).map fun z ↦ σ (.n (slB v% "slice" z)) with hslE
  have hslices : slices.length = 64 := by simp [hslE]
  have hsget : ∀ z < 64, LoadHolds rd (σ (.n v% "slices")) z (slices.getD z 0) := fun z hz ↦ by
    rw [hslE, List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map, List.getElem_range]
    exact hslL z hz
  -- the check
  have hsp : ReadsAt rd (σ (.n v% "slot_z")) (pt.drop τ) := by
    intro k hk
    rw [h708, loadHolds_mul_gen_pow, List.getElem_drop]
    exact hptR _ (by simp at hk; omega)
  have hzA : ReadsAt rd (σ (.n v% "z_vals")) (pt.take 4) := fun k hk ↦ by
    rw [List.getElem_take]; exact hptR k (by simp at hk; omega)
  obtain ⟨lanes, loc, hlen, hlocL, hw, l2616, lE, h714, hst, h10, hret⟩ :=
    vkFinT_holds hτ1 hτ2 h12 (by simp [hptL, qkeccakSlotBits_eq']) hsp hcr' h695 hsget
      (by simp; omega) hzA h161 hcsL hcs hesL hes hrunS hb
  have hc'pt : c'.point.length = τ - 3 := hcr'.2.1
  have hc'mu : c'.mu.length = 16 := hcr'.1
  have hfin : dot (vkWeights τ (chis.take τ) (es, σ (.n v% "in_value"))
      (keccakFirstClaim (chis.take τ) [σ (.n v% "seg_r")] (keccakOutputWeights cs, σ (.n v% "out_value"))
          (σ (.n v% "committed")))
      c' (σ (.n v% "gamma")) pt) slices = σ (.n v% "final_claim") := by
    rw [vk_check hτ1 (by simp; omega) (es, σ (.n v% "in_value")) (σ (.n v% "out_value")) (σ (.n v% "committed"))
        (σ (.n v% "seg_r")) hc'pt hc'mu
      hlocL hw (σ (.n v% "gamma")) (by rw [hptL, qkeccakSlotBits_eq']) hslices, h714,
      loadHolds_unique l2616 l3, loadHolds_unique lE l4]
  -- the run
  have habs : (⟨(⟨S, []⟩ : Fs).perm, []⟩ : Fs).absorb (σ (.n v% "committed")) dsObserve =
      ⟨(⟨S, []⟩ : Fs).perm, [(σ (.n v% "committed"), dsObserve)]⟩ := by
    simp [Fs.absorb, rateScalars]
  have hrun := vk_runsTo τ (chis.take τ) (keccakOutputWeights cs, σ (.n v% "out_value")) (es, σ (.n v% "in_value"))
    (s0 := ⟨S, []⟩) (ms := ms) hsq (by rw [habs]; exact hrunL) hsqg hmsL hP hslices hfin
  rw [hs4] at hrun
  have hslR8 : ReadsAt rd (σ (.n v% "slices")) slices := fun z hz ↦ by
    have := hsget z (by rw [hslices] at hz; exact hz)
    rwa [List.getD_eq_getElem _ _ hz] at this
  have hfl : (ms.flatMap fun m ↦ [m.1, m.2]).length = 2 * ms.length := pairs_length ms
  have e644 : σ (.n v% "cursor@1") * gen ^ 1 * gen ^ xsL.length = σ (.n v% "cursor@13") := by rw [h644, pow_one]
  have e713 : σ (.n v% "cursor@1") * gen ^ 1 * gen ^ xsL.length * gen ^ (ms.flatMap fun m ↦ [m.1, m.2]).length =
      σ (.n v% "slot_cursor") := by rw [e644, h713, hfl, hmsL]
  refine ⟨[σ (.n v% "committed")] ++ xsL ++ ms.flatMap (fun m ↦ [m.1, m.2]) ++ slices, pt, slices,
    σ (.n (vkE + 7)), _, ?_, hrun, hpend, hptR, hslR8, hptL, hslices, hst.ptrOf, ?_⟩
  · rw [List.append_assoc, List.append_assoc, readsAt_append, readsAt_append, readsAt_append]
    refine ⟨fun k hk ↦ ?_, ?_, ?_, ?_⟩
    · simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simpa using l81
    · simpa using hxsL
    · rw [List.length_singleton, e644]; exact hmsR
    · rw [List.length_singleton, e713]; exact hslR
  · rw [← hret, h10, ← e713, hmf]
    simp only [List.length_append, List.length_singleton, pow_add, mul_assoc, hslices, Fs.squeeze]

end
end LeanVM.Guest.B1.VerifySub
