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
import LeanVM.Guest.Value.Tower
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# `verify_keccak`, assembled

The body is `vkT` (`vk_body`); its sections (`vkHeadT_holds`, `vkFirstT_holds`, `vkStepsT_holds`,
`vkOpenT_holds`, `slicesT_holds`, `vkFinT_holds`) give the sponge runs, the reads and the check,
`vk_check` the check as `verifyKeccak` states it, and `vk_runsTo` composes them into
`verifyKeccak`'s run.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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
  rw [show (fn% «verify_keccak»).params = (List.range 11).map V.n from rfl] at hpar
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
    List.cons_append] at hpar
  subst hpar
  simp only [MeaningVerifyKeccak]
  intro hf hrows S ht htabs τ chis cs es hτ1 hτ2 htg hchiL hchi hcsL hcs hesL hes
  rw [show Fn.body fn% «verify_keccak» = vkT from vk_body, vkT, holdsList_append, holdsList_append,
      holdsList_append, holdsList_append, holdsList_append] at hb
  -- the head
  obtain ⟨h12, -, h28, h42, h59, -, z61, z62, ⟨S1, hsq, ht65⟩, l63, ⟨l66, p66⟩, hb⟩ :=
    vkHeadT_holds hf hrows ht hτ1 hτ2 htg hb
  have hseg : LoadHolds rd (σ (.n 3)) τ (σ (.n 63)) := by
    rw [h59, loadHolds_mul_gen_pow, Nat.add_zero] at l63; exact l63
  -- the first claim
  obtain ⟨hcr1, hb⟩ := vkFirstT_holds hτ1 hchiL hchi hseg l63 hcsL hcs hb
  -- the layers
  have hw0 : ∀ i < 7, (keccakFirstClaim (chis.take τ) [σ (.n 63)] (keccakOutputWeights cs, σ (.n 6))
      (σ (.n 66))).weights.getD (2 ^ i - 1) 0 = flip0W cs (2 ^ i - 1) * gen ^ (2 ^ i - 1) := by
    intro i hi
    have : 2 ^ i ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [keccakFirstClaim]
    exact flip0_eq cs (by omega)
  obtain ⟨xsL, c', S2, hxsL, hrunL, ht634, hcr', h635, hb⟩ :=
    vkStepsT_holds hf hrows ht65 hτ1 hτ2 h12 h28 h42 hcr1 hcsL hcs hw0 p66 hK htabs hb
  -- the opening's sumcheck
  obtain ⟨S3, ms, pt, s4, hsqg, hmsL, hmsR, hP, hptR, hpe4, ht687, h688, h683, l3, l4, h670, hb⟩ :=
    vkOpenT_holds hf hrows ht634 hτ1 hτ2 h12 htg z61 z62 hchiL hchi hcr' hb
  have hptL : pt.length = τ + qkeccakSlotBits := by
    have := plainRun_length ms (c'.value + σ (.n 636) * (σ (.n 66) + σ (.n 636) * σ (.n 5)))
      ⟨S3, []⟩
    rw [hP, hmsL] at this; exact this
  -- the slices
  have hs4 : s4 = ⟨s4.state, []⟩ := Fs.eq_of_pend hpe4
  obtain ⟨hslR, hslL, hpend, htokS, hb⟩ := slicesT_holds (cur := .n 688) (dst := .n 8) hf hrows
    ht687 z61 hb
  set slices := (List.range 64).map fun z ↦ σ (.n (slB 690 z)) with hslE
  have hslices : slices.length = 64 := by simp [hslE]
  have hsget : ∀ z < 64, LoadHolds rd (σ (.n 8)) z (slices.getD z 0) := fun z hz ↦ by
    rw [hslE, List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map, List.getElem_range]
    exact hslL z hz
  -- the check
  have hsp : ReadsAt rd (σ (.n 683)) (pt.drop τ) := by
    intro k hk
    rw [h683, loadHolds_mul_gen_pow, List.getElem_drop]
    exact hptR _ (by simp at hk; omega)
  have hzA : ReadsAt rd (σ (.n 7)) (pt.take 4) := fun k hk ↦ by
    rw [List.getElem_take]; exact hptR k (by simp at hk; omega)
  obtain ⟨lanes, loc, hlen, hlocL, hw, l2419, l3332, h689, h3338, h3341, hret⟩ :=
    vkFinT_holds hτ1 hτ2 h12 (by simp [hptL, qkeccakSlotBits_eq']) hsp hcr' h670 hsget
      (by simp; omega) hzA l63 hcsL hcs hesL hes hb
  have hc'pt : c'.point.length = τ - 3 := hcr'.2.1
  have hc'mu : c'.mu.length = 16 := hcr'.1
  have hfin : dot (vkWeights τ (chis.take τ) (es, σ (.n 5))
      (keccakFirstClaim (chis.take τ) [σ (.n 63)] (keccakOutputWeights cs, σ (.n 6)) (σ (.n 66)))
      c' (σ (.n 636)) pt) slices = σ (.n 689) := by
    rw [vk_check hτ1 (by simp; omega) (es, σ (.n 5)) (σ (.n 6)) (σ (.n 66)) (σ (.n 63)) hc'pt hc'mu
      hlocL hw (σ (.n 636)) (by rw [hptL, qkeccakSlotBits_eq']) hslices, h689,
      loadHolds_unique l2419 l3, loadHolds_unique l3332 l4]
  -- the run
  have habs : (⟨S1, []⟩ : Fs).absorb (σ (.n 66)) dsObserve = ⟨S1, [(σ (.n 66), dsObserve)]⟩ := by
    simp [Fs.absorb, rateScalars]
  have hrun := vk_runsTo τ (chis.take τ) (keccakOutputWeights cs, σ (.n 6)) (es, σ (.n 5))
    (s0 := ⟨S, [(σ (.n 5), dsObserve)]⟩) (ms := ms) hsq (by rw [habs]; exact hrunL) hsqg hmsL hP
    hslices hfin
  rw [hs4] at hrun
  have hslR8 : ReadsAt rd (σ (.n 8)) slices := fun z hz ↦ by
    have := hsget z (by rw [hslices] at hz; exact hz)
    rwa [List.getD_eq_getElem _ _ hz] at this
  have hfl : (ms.flatMap fun m ↦ [m.1, m.2]).length = 2 * ms.length := pairs_length ms
  have e635 : σ (.n 1) * gen ^ 1 * gen ^ xsL.length = σ (.n 635) := by rw [h635, pow_one]
  have e688 : σ (.n 1) * gen ^ 1 * gen ^ xsL.length * gen ^ (ms.flatMap fun m ↦ [m.1, m.2]).length =
      σ (.n 688) := by rw [e635, h688, hfl, hmsL]
  refine ⟨[σ (.n 66)] ++ xsL ++ ms.flatMap (fun m ↦ [m.1, m.2]) ++ slices, pt, slices, σ (.n 3338),
    _, ?_, hrun, hpend, hptR, hslR8, hptL, hslices, ?_, ?_⟩
  · rw [List.append_assoc, List.append_assoc, readsAt_append, readsAt_append, readsAt_append]
    refine ⟨fun k hk ↦ ?_, ?_, ?_, ?_⟩
    · simp only [List.length_singleton, Nat.lt_one_iff] at hk
      subst hk
      simpa using l66
    · simpa using hxsL
    · rw [List.length_singleton, e635]; exact hmsR
    · rw [List.length_singleton, e688]; exact hslR
  · rw [h3338]; exact htokS
  · rw [← hret, h3341, ← e688]
    simp only [List.length_append, List.length_singleton, pow_add, mul_assoc, hslices]

end
end LeanVM.Guest.B1.VerifySub
