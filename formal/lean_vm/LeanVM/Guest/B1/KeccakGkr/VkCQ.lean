/-
  LeanVM.Guest.B1.KeccakGkr.VkCQ

  The pointers `verify_keccak` loads through, on its layout.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.VkCL
import LeanVM.Guest.B1.KeccakGkr.VkCE
import LeanVM.Guest.B1.KeccakGkr.VkCC
import LeanVM.Guest.B1.KeccakGkr.VkCA
import LeanVM.Guest.B1.KeccakGkr.VkChecks
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Protocol.Verifier.EqKernel
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The openings, on the layout

`rets_good`: a call's returns are the oracle's. `step_rets`: layer `s`'s returns are its honest
ones. `out_on`: the committed outputs' opening holds on the layout, its check by the honest run's.
-/

/-!
# The steps, on the layout

`CL_mem`: on a memory holding the layout, claim `s`'s record and buffers (`CL`) are in memory:
the first in `verify_keccak`'s buffers, the later ones in its claim records and the previous
layer's buffers. `mem_steps`: step `s`'s statements are the body's.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

theorem mem_steps : ∀ s < 12, ∀ st ∈ stepT s (stepB s) (stepCap s) (stepCur s) (stepCb s) (stepPn s),
    st ∈ vkStepsT := by
  intro s hs st hst
  rw [vkStepsT]
  interval_cases s
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hst)))))))))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))))))))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))))))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))))))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst))))
  · exact (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))
  · exact (List.mem_append_left _ (List.mem_append_right _ hst))
  · exact (List.mem_append_right _ hst)

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE olE zvE slE tbE stE : ℕ} {ls : ℕ → ℕ}

theorem outWs_length (s : ℕ) : (D.outWs ls s).length = 22 := by
  simp [outWs, LayerData.outW, LayerData.next, layerClaim, keccakInstanceWeights_length]

theorem cw0_length (h : D.Ok) : (D.cw0 B).length = 22 := by simp [cw0, c0_mu h]

/-- Claim `s + 1`'s record, in the claim records. -/
theorem claims_slice (h : D.Ok) {k : ℕ} (hk : k < 12)
    (hc : ReadsAt rd (ptr (B + D.o201)) (D.claims B ls)) :
    ReadsAt rd (ptr (B + D.o201 + 22 * (k + 1))) (D.outWs ls k) := by
  rw [claims, flatMap_range_split _ hk] at hc
  have := readsAt_mid (A := D.cw0 B ++ (List.range k).flatMap (D.outWs ls))
    (by simpa only [List.append_assoc] using hc)
  rw [ptr_mul_gen, List.length_append, cw0_length h,
    flatMap_range_length _ (fun j _ ↦ outWs_length j)] at this
  rwa [show B + D.o201 + (22 + k * 22) = B + D.o201 + 22 * (k + 1) by ring] at this

/-- The first claim's record, in the claim records. -/
theorem claims_first (hc : ReadsAt rd (ptr (B + D.o201)) (D.claims B ls)) :
    ReadsAt rd (ptr (B + D.o201 + 22 * 0)) (D.cw0 B) :=
  (readsAt_append.1 hc).1

/-- The first claim's lanes, in the lane coordinates' tree. -/
theorem lanes_first (ht : ReadsAt rd (ptr (B + D.o274)) (eqLevels D.rl 5)) :
    ReadsAt rd (ptr (B + D.o274 + 30)) ((eqKernel D.rl).take 25) := by
  rw [eqLevels_succ] at ht
  have := (readsAt_append.1 ht).2
  rw [ptr_mul_gen, eqLevels_length (by rw [rl_length]; norm_num),
    show D.rl.take (4 + 1) = D.rl from List.take_of_length_le (by rw [rl_length])] at this
  intro k hk
  simp only [List.length_take, eqKernel_length, rl_length] at hk
  rw [List.getElem_take]
  exact this k (by simp [eqKernel_length, rl_length]; omega)

/-- **Claim `s`'s record and buffers, in memory.** -/
theorem CL_mem (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {s : ℕ} (hs : s < 12) :
    MemL rd ((D.CL B ls s).L (firstOf s) (D.layer s).c) := by
  obtain ⟨m58, -, m201, -, m274, -, -⟩ := own_mem (by have := h.1; omega) hm.own
  rcases s with _ | k
  · intro q hq
    simp only [CL, ClaimLay.L, firstOf, ↓reduceIte, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact claims_first m201
    · exact m58
    · exact lanes_first m274
  · have hk : k < 12 := by omega
    have hL := hm.lay k hk
    rw [layerBufs_eq] at hL
    have hc : (D.layer (k + 1)).c = (D.layer k).next (firstOf k) := by
      show (D.chain (k + 1)).1 = _
      rw [D.layer_succ h hk]
    intro q hq
    simp only [CL, ClaimLay.L, show firstOf (k + 1) = 0 from rfl, show (0 : ℕ) ≠ 1 by decide,
      ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | rfl | rfl
    · exact claims_slice h hk m201
    · rw [hc, show ((D.layer k).next (firstOf k)).point = (D.layer k).chs (firstOf k) from rfl]
      exact hL _ (by simp)
    · exact hL _ (by simp)
    · exact hL _ (by simp)
    · have hw := (D.CL_ok h B ls (s := k + 1) (by omega)).2.2.2.2.2.2.2.2.2
      simp only [show firstOf (k + 1) = 0 from rfl, zero_ne_one, ↓reduceIte] at hw
      rw [hw.2.2.2]
      exact hL _ (by simp [CL])

theorem step_bounds : ∀ s < 12, 157 ≤ stepT0 s (stepB s) ∧ 19 ≤ stepB s ∧
    stepCb s < stepT0 s (stepB s) ∧ stepPn s < stepT0 s (stepB s) := by decide +kernel

/-- **Step `s`, on the layout**: from the claim records' pointers it reads (`cb`: claim `s`'s,
`pn`: claim `s + 1`'s, as the step before computed them). -/
theorem step_on (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) {s : ℕ} (hs : s < 12)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (D.τ - 4))
    (h201 : σ (.n (val% «verify_keccak» "claims")) = ptr (B + D.o201)) (h274 : σ (.n (val% «verify_keccak» "lane_tree")) = ptr (B + D.o274))
    (hcb : 1 ≤ s → σ (.n (stepCb s)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s - 1)))
    (hpn : 1 ≤ s → σ (.n (stepPn s)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s)) :
    σ (.n (stepT0 s (stepB s) - 1)) = keccakIota D.τ s (D.layer s).c ∧
    (s = 0 → σ (.n (stepT0 s (stepB s) + 1)) = σ (.n (val% «verify_keccak» "cursor@1")) * gen ∧
      σ (.n (stepT0 s (stepB s) + 3)) = gen ^ (D.τ - 3) ∧
      σ (.n (stepT0 s (stepB s) + 5)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * 1)) ∧
    (s ≠ 0 → σ (.n (stepT0 s (stepB s))) = 0 ∧ σ (.n (stepT0 s (stepB s) + 1)) = 0 ∧
      σ (.n (stepT0 s (stepB s) + 3)) = gen ^ (D.τ - 3) ∧
      σ (.n (stepT0 s (stepB s) + 5)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * s) ∧
      σ (.n (stepT0 s (stepB s) + 7)) = σ (.n (val% «verify_keccak» "claims")) * gen ^ (22 * (s + 1))) ∧
    ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ
        (stepT s (stepB s) (stepCap s) (stepCur s) (stepCb s) (stepPn s)) next kret := by
  have hτ1 := h.1
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hg : ∀ st ∈ stepT s (stepB s) (stepCap s) (stepCur s) (stepCb s) (stepPn s),
      GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (mem_steps s hs st hst)))))
  rw [stepT_split] at hg ⊢
  have hgC : ∀ st ∈ stepCore s (stepB s), GoodS rd vkSt (D.w B curE) σ st :=
    fun st hst ↦ hg st (List.mem_append_left _ hst)
  have hgT := fun st hst ↦ hg st (List.mem_append_right _ hst)
  obtain ⟨hbT, hbB, hcbT, hpnT⟩ := step_bounds s hs
  -- the claim's record
  have hcr := ClaimLay.claimRec (D.CL_ok h B ls hs.le) (CL_mem h hm hs)
  have hbc : (D.CL B ls s).bclaim = B + D.o201 + 22 * s := by cases s <;> rfl
  rw [hbc, ← ptr_mul_gen, ← h201] at hcr
  have hyL : (D.layer s).y = D.τ - 3 := D.layer_y h (by omega)
  obtain ⟨-, hptL, -, -, -, ⟨pp, hpp, hpt⟩, lp, lanes, hlp, hlen, hlanes, hrest⟩ := hcr
  have hpp' := (loadHolds_mul_gen_pow rd _ _ _ _).1 hpp
  -- the flips
  obtain ⟨hF, HF⟩ : (∀ i ∈ iotaUsed s, σ (.n (flipOf s (stepB s + 6) i)) =
        (D.layer s).c.weights.getD (2 ^ i - 1) 0) ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (flipsT s (stepB s + 6)) next kret := by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · obtain ⟨-, -, -, -, m274, -, -⟩ := own_mem (by omega) hm.own
      have hL0 : LoadHolds rd (σ (.n (val% «verify_keccak» "lane_tree"))) 30 ((eqKernel D.rl).getD 0 0) := by
        rw [h274]
        have := lanes_first m274 0 (by simp [eqKernel_length, rl_length])
        rw [← ptr_mul_gen, loadHolds_mul_gen_pow] at this
        rw [List.getD_eq_getElem _ _ (by simp [eqKernel_length, rl_length])]
        simpa using this
      exact flips0_complete hσ hgC (step_ker 0 (by norm_num)) hL0 fun z hz ↦ by
        rw [layer_zero_c, c0, vkFirst_weights _ _ _ _ _ (by omega), Nat.div_eq_of_lt hz,
          Nat.mod_eq_of_lt hz, ← gen_pow_eq_eOfNat hz]
    · have hf0 : firstOf s = 0 := by unfold firstOf; split <;> omega
      simp only [hf0, show (0 : ℕ) = 1 ↔ False by decide, decide_false, Bool.false_eq_true,
        ↓reduceIte] at hrest
      obtain ⟨-, fl, -, -, -, -, hfl, hflR, -⟩ := hrest
      exact flipsL_complete (by omega) hσ hgC (step_ker s hs)
        ((loadHolds_mul_gen_pow rd _ _ _ _).1 hfl) hflR
  -- the core
  obtain ⟨hio, HC⟩ := stepCore_of_flips hs hbB hσ hgC (step_ker s hs) hτ1 h17 hpp' hpt
    (by rw [hptL, hyL]) hF HF
  refine ⟨hio, fun hs0 ↦ ?_, fun hs0 ↦ ?_, fun {next kret} hn ↦ ?_⟩
  · subst hs0
    obtain ⟨e1, e3, e5, -⟩ := tail0_complete hbT hgT h17 (by omega)
    exact ⟨e1, e3, e5⟩
  · obtain ⟨e0, e1, e3, e5, e7, -⟩ := tailL_complete (by omega) (by omega) hcbT hpnT hgT h17
      (by omega)
    refine ⟨e0, e1, e3, ?_, ?_⟩
    · rw [e5, hcb (by omega), mul_assoc, ← pow_add]; congr 2; omega
    · rw [e7, hpn (by omega), mul_assoc, ← pow_add]; congr 2
  · rw [holdsList_append]
    refine HC ?_
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · exact (tail0_complete hbT hgT h17 (by omega)).2.2.2 hn
    · exact (tailL_complete (by omega) (by omega) hcbT hpnT hgT h17 (by omega)).2.2.2.2.2 hn

end VkData

end
end LeanVM.Guest.B1.VerifySub

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- **A call's returns are the oracle's.** -/
theorem rets_good {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {pre : List Stmt}
    (hg : ∀ s ∈ pre, pinB s = false → GoodS rd S w σ s) :
    ∀ x ∈ pre.filterMap Main.Stmt.callS, ∀ v ∈ x.2.2.2, σ v = w v.idx := by
  intro x hx v hv
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  cases s with
  | call f args rets =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hsx
    subst hsx
    exact hg _ hs rfl v hv
  | callIf c f args =>
    simp only [Main.Stmt.callS, Option.some.injEq] at hsx
    subst hsx
    simp at hv
  | _ => simp [Main.Stmt.callS] at hsx

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE olE zvE slE tbE stE : ℕ} {ls : ℕ → ℕ}

theorem calls_good (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) :
    ∀ x ∈ vkCalls, ∀ v ∈ x.2.2.2, σ v = D.w B curE v.idx := by
  have hg : ∀ s ∈ vkPre, pinB s = false → GoodS rd vkSt (D.w B curE) σ s := fun s hs hp ↦ by
    subst hσd; exact (val_good h).2.1 s (by rw [vkT_pre]; exact List.mem_append_left _ hs) hp
  rw [← vkPre_kernel.2.2.2.2]
  exact rets_good hg

/-- **Layer `s`'s returns are its honest ones.** -/
theorem step_rets (h : D.Ok) {σ : Val} (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) {s : ℕ}
    (hs : s < 12) {j : ℕ} (hj : j < 6) :
    σ (.n (stepE s - 6 + j)) = ((D.layer s).rets (firstOf s) (ptr (curE + D.lcur s))).getD j 0 := by
  have hm : stepCall s ∈ vkCalls :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩))
  have hE := stepE_eq s hs
  have hv : V.n (stepE s - 6 + j) ∈ (stepCall s).2.2.2 := by
    rcases Nat.eq_zero_or_pos s with rfl | hs0
    · simp only [stepCall, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨j, hj, by simp only [stepTailSz, ↓reduceIte] at hE; congr 1⟩
    · simp only [stepCall, show s ≠ 0 by omega, ↓reduceIte, List.mem_map, List.mem_range]
      exact ⟨j, hj, by simp only [stepTailSz, show s ≠ 0 by omega, ↓reduceIte] at hE; congr 1; omega⟩
  rw [calls_good h hσd _ hm _ hv]
  exact w_layer hs hj

theorem beta_cap_length (s : ℕ) : ((D.layer s).beta (firstOf s)).2.cap.length = 5 :=
  (sq_ok _).2

theorem rets_cap (h : D.Ok) {s : ℕ} (hs : s < 12) {cur : E} {j : ℕ} (hj : j < 5) :
    ((D.layer s).rets (firstOf s) cur).getD j 0 = (D.chain (s + 1)).2.cap.getD j 0 := by
  rw [D.layer_succ h hs, LayerData.rets,
    List.getD_append _ _ _ _ (by rw [beta_cap_length]; exact hj)]

theorem rets_cur (h : D.Ok) {s : ℕ} (hs : s < 12) :
    ((D.layer s).rets (firstOf s) (ptr (curE + D.lcur s))).getD 5 0 = ptr (curE + D.lcur (s + 1)) := by
  rw [LayerData.rets, List.getD_append_right _ _ _ _ (by rw [beta_cap_length]),
    beta_cap_length, ptr_mul_gen, D.layer_y h hs.le]
  simp only [Nat.sub_self, List.getD_cons_zero, lcur]
  congr 1
  ring

theorem L_cap (h : D.Ok) (j : ℕ) :
    D.L.2.cap.getD j 0 = (D.chain 12).2.cap.getD j 0 := by rw [L_eq h]

/-- **The committed outputs' opening, on the layout.** -/
theorem out_on (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ D.τ)
    (h9 : σ (.n (val% «verify_keccak» "z_vals")) = ptr zvE) (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (D.τ - 4)) (h58 : σ (.n (val% «verify_keccak» "point")) = ptr B)
    (h274 : σ (.n (val% «verify_keccak» "lane_tree")) = ptr (B + D.o274)) :
    (cap5 910).map σ = D.L.2.cap ∧ σ (.n (val% «verify_keccak» "cursor@13")) = D.cL curE ∧
      σ (.n (val% «verify_keccak» "out_slot")) = ptr zvE * gen ^ D.τ ∧ σ (.n (val% «verify_keccak» "fs0@14~7")) = 0 ∧ σ (.n (val% «verify_keccak» "fs0@14~8")) = 0 ∧
      (∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@14") + j)) = (D.oRets curE).getD j 0) ∧ σ (.n (val% «verify_keccak» "x@2")) = D.word ∧
      (σ (.n (val% «verify_keccak» "word_rate[0]")), σ (.n (val% «verify_keccak» "word_rate[1]"))) = Keccak.scalarCells D.word dsObserve ∧
      σ (.n (val% «verify_keccak» "s57#1")) = 1 + gen ^ (D.τ - 4) ∧ σ (.n (val% «verify_keccak» "s57#2")) = 1 ∧ σ (.n (val% «verify_keccak» "s57#4")) = ptr zvE * gen ^ 4 ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkOutT next kret := by
  have hτ1 := h.1
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hg : ∀ st ∈ vkOutT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hst)))
  -- the calls' returns
  have hcg := calls_good h hσd
  have eO : ∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@14") + j)) = (D.oRets curE).getD j 0 := fun j hj ↦ by
    rw [hcg (none, fn_idx% «keccak_plain_rounds__L6_L0», [.n (val% «verify_keccak» "fs0@13"), .n (val% «verify_keccak» "fs1@13"), .n (val% «verify_keccak» "fs2@13"), .n (val% «verify_keccak» "fs3@13"), .n (val% «verify_keccak» "fs4@13"),
      .n (val% «verify_keccak» "fs0@14~7"), .n (val% «verify_keccak» "fs0@14~8"), .n (val% «verify_keccak» "cursor@13"), .n (val% «verify_keccak» "x@1"), .n (val% «verify_keccak» "out_slot"), .n (val% «verify_keccak» "tabs")], (List.range 7).map fun j ↦ .n ((val% «verify_keccak» "fs0@14") + j))
      (by simp [vkCalls]) _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)]
    exact w_o hj
  have hcL : D.L.2.cap.length = 5 := (L_ok h).2
  have hoc : ∀ j < 5, (D.oRets curE).getD j 0 = D.O.2.2.cap.getD j 0 := fun j hj ↦ by
    rw [oRets, List.getD_append _ _ _ _ (by rw [(O_ok h).2]; exact hj)]
  have e3699 : σ (.n (val% «verify_keccak» "cursor@14")) = ptr (curE + D.lcur 12 + 12) := by
    have := eO 5 (by norm_num)
    rw [this, oRets, List.getD_append_right _ _ _ _ (by rw [(O_ok h).2]), (O_ok h).2]
    simp [cL, ptr_mul_gen]
  have e3700 : σ (.n (val% «verify_keccak» "out_value")) = D.O.2.1 := by
    have := eO 6 (by norm_num)
    rw [this, oRets, List.getD_append_right _ _ _ _ (by rw [(O_ok h).2]; norm_num), (O_ok h).2]
    rfl
  -- the memory
  obtain ⟨m58, -, -, -, m274, -, -⟩ := own_mem (by omega) hm.own
  have mop := memL_entry hm.lin (b := zvE) (ws := D.op) (by simp [lin])
  obtain ⟨-, -, -, mword, -⟩ := xs_reads h (memL_entry hm.lin (b := curE) (ws := D.xs) (by simp [lin]))
  have hslot : ReadsAt rd (σ (.n (val% «verify_keccak» "z_vals")) * σ (.n (val% «verify_keccak» "tau_g"))) D.O.1 := by
    rw [h9, h6]
    rw [op_eq] at mop
    have := (readsAt_append.1 mop).2
    rwa [inst_length h] at this
  have hr0 : LoadHolds rd (σ (.n (val% «verify_keccak» "point")) * σ (.n (val% «verify_keccak» "pack_g"))) 0 (D.seg.getD 0 0) := by
    rw [h58, h17, loadHolds_mul_gen_pow, add_zero, ← c0_point_seg h]
    exact ClaimLay.getD_load m58 (by rw [LeanVM.Guest.B1.VerifySub.VkData.c0_point h]; omega)
  have hL : ∀ lane < 25, LoadHolds rd (σ (.n (val% «verify_keccak» "lane_tree"))) (30 + lane) ((eqKernel D.rl).getD lane 0) := by
    intro lane hl
    have := lanes_first m274 lane (by simp [eqKernel_length, rl_length]; omega)
    rw [← ptr_mul_gen, loadHolds_mul_gen_pow] at this
    rw [h274, List.getD_eq_getElem _ _ (by simp [eqKernel_length, rl_length]; omega)]
    simpa using this
  -- the check
  have hchk : (∑ lane ∈ range 25, (∑ m ∈ range 1, eqAt [D.seg.getD 0 0] m *
      eqAt D.O.1 (25 * (1 + m) + lane)) * (eqKernel D.rl).getD lane 0) * D.word = σ (.n (val% «verify_keccak» "out_value")) := by
    have hspec := vk_out_check (τ := D.τ) D.inst D.outs D.committed (D.seg.getD 0 0) D.rl
      (by simp [inst_length h]) (O1_length h) (word := 1) (mul_one _)
    rw [mul_one] at hspec
    rw [← hspec, e3700]
    have := h.2.2.2.2.2.2.2.2.2.2.1
    rw [← this]
    congr 4
  obtain ⟨e3691, -, e3701, cells, -, e3971, e3972, e3974, H⟩ :=
    vkOut_complete hσ hg h17 (by rw [e3699]; exact mword) hslot (O1_length h) hr0 hL hchk
  have gA : ∀ a, Stmt.atom a ∈ vkOutT → Good rd vkSt (D.w B curE) σ a := fun a h ↦ hg _ h
  have c3692 : σ (.n (val% «verify_keccak» "fs0@14~7")) = Guest.word 0 0 :=
    gA (.const (.n (val% «verify_keccak» "fs0@14~7")) (Guest.word 0 0)) (by simp [vkOutT])
  have c3693 : σ (.n (val% «verify_keccak» "fs0@14~8")) = Guest.word 0 0 :=
    gA (.const (.n (val% «verify_keccak» "fs0@14~8")) (Guest.word 0 0)) (by simp [vkOutT])
  refine ⟨?_, ?_, by rw [e3691, h9, h6], by rw [c3692, word_zero], by rw [c3693, word_zero], eO,
    e3701, cells, by rw [e3971, h17], e3972, by rw [e3974, h9], H⟩
  · apply List.ext_getElem (by simp [cap5, hcL])
    intro j h1 h2
    simp only [cap5, List.length_map, List.length_cons, List.length_nil] at h1
    rw [← List.getD_eq_getElem _ 0 h2, L_cap h, ← rets_cap h (by norm_num : 11 < 12)
      (cur := ptr (curE + D.lcur 11)) (by omega), ← step_rets h hσd (by norm_num) (by omega : j < 6)]
    interval_cases j <;> rfl
  · have := step_rets h hσd (by norm_num : 11 < 12) (j := 5) (by norm_num)
    rw [rets_cur h (by norm_num)] at this
    exact this

end VkData

end
end LeanVM.Guest.B1.VerifySub

/-!
# The inputs' opening and the return, on the layout

`in_on`: the inputs' opening holds on the layout, and the sponge after the slices is the honest
run's (`D.sF`: a full queue, its permutation's capacity the slices' last). `fin_on`: the inputs' check holds by the honest
run's, and the body returns the honest words.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE olE zvE slE tbE stE : ℕ} {ls : ℕ → ℕ}

theorem L_next (h : D.Ok) : D.L.1 = (D.layer 11).next (firstOf 11) := by
  rw [L_eq h, D.layer_succ h (by norm_num : 11 < 12)]

/-- The last claim's record. -/
theorem outWs_last (h : D.Ok) : D.outWs ls 11 = [D.L.1.value, sumE D.L.1.mu, ptr (ls 11),
    ptr (ls 11 + (D.layer 11).y + 88), ptr (ls 11 + (D.layer 11).y + 77),
    ptr (ls 11 + (D.layer 11).y + 113)] ++ D.L.1.mu := by
  rw [outWs, LayerData.outW, L_next h]

/-- The last claim's record, in memory. -/
theorem last_rec (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) :
    ∀ k < 22, LoadHolds rd (ptr (B + D.o201)) (264 + k) ((D.outWs ls 11).getD k 0) := by
  intro k hk
  obtain ⟨-, -, m201, -⟩ := own_mem (by have := h.1; omega) hm.own
  have := claims_slice h (by norm_num : 11 < 12) m201
  rw [← ptr_mul_gen] at this
  have := ClaimLay.getD_load this (k := k) (by rw [outWs_length]; exact hk)
  rwa [loadHolds_mul_gen_pow] at this

theorem point_low (h : D.Ok) {t : ℕ} (ht : t < 4) : D.point.getD t 0 = D.I.1.getD t 0 := by
  rw [point, List.append_assoc, List.getD_append _ _ _ _ (by rw [I1_length h]; exact ht)]

theorem sRets_cap (h : D.Ok) : (List.range 5).map (fun j ↦ (D.sRets curE).getD j 0) = D.S.2.2.cap := by
  apply List.ext_getElem (by simp [(S_ok h).2])
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_range, sRets]
  rw [List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h2]

/-- **The inputs' opening, on the layout.** -/
theorem in_on (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) (h6 : σ (.n (val% «verify_keccak» "tau_g")) = gen ^ D.τ)
    (h9 : σ (.n (val% «verify_keccak» "z_vals")) = ptr zvE) (h10 : σ (.n (val% «verify_keccak» "slices")) = ptr slE) (h201 : σ (.n (val% «verify_keccak» "claims")) = ptr (B + D.o201))
    (h3699 : σ (.n (val% «verify_keccak» "cursor@14")) = ptr (curE + D.lcur 12 + 12)) :
    σ (.n (val% «verify_keccak» "fs0@15~8")) = ptr (curE + D.lcur 12 + 12) * gen ∧ σ (.n (val% «verify_keccak» "fs0@15~9")) = D.L.1.value ∧
      σ (.n (val% «verify_keccak» "fs0@15~11")) = ptr zvE * gen ^ 39 ∧ (∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@15") + j)) = (D.iRets curE).getD j 0) ∧
      σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval D.L.1.mu D.I.1 ∧ σ (.n (val% «verify_keccak» "in_slot")) = ptr zvE * gen ^ 39 * gen ^ D.τ ∧
      σ (.n (val% «verify_keccak» "fs0@16~7")) = 0 ∧ σ (.n (val% «verify_keccak» "fs0@16~8")) = 0 ∧ (∀ j < 7, σ (.n ((val% «verify_keccak» "fs0@16") + j)) = (D.sRets curE).getD j 0) ∧
      D.sF.pend.length = rateScalars ∧ capOf D.sF.perm = (cap5 1735).map σ ∧
      ∀ {next : Prop} {kret : List E → Prop}, next →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkInT next kret := by
  have hτ1 := h.1
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hg : ∀ st ∈ vkInT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_left _ (List.mem_append_right _ hst))
  -- the memory
  have hrec := last_rec h hm
  rw [outWs_last h] at hrec
  obtain ⟨-, -, -, -, -, -, m3987⟩ := own_mem (by omega) hm.own
  have mpt := memL_entry hm.lin (b := zvE + qkeccakVarsCap) (ws := D.point) (by simp [lin])
  obtain ⟨-, -, -, -, -, -, msl⟩ := xs_reads h (memL_entry hm.lin (b := curE) (ws := D.xs)
    (by simp [lin]))
  have msl' := memL_entry hm.lin (b := slE) (ws := D.slices) (by simp [lin])
  have hmuL : D.L.1.mu.length = 16 := by rw [L_next h]; exact keccakInstanceWeights_length _
  have hv : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 264 D.L.1.value := by
    rw [h201]; simpa using hrec 0 (by norm_num)
  have hmu : ∀ k < 16, LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (270 + k) (D.L.1.mu.getD k 0) := by
    intro k hk
    have := hrec (6 + k) (by omega)
    rw [List.getD_append_right _ _ _ _ (by simp)] at this
    rw [h201, show 270 + k = 264 + (6 + k) by omega]
    simpa using this
  have hlow : ∀ t < 4, LoadHolds rd (σ (.n (val% «verify_keccak» "z_vals"))) (39 + t) (D.I.1.getD t 0) := by
    intro t ht
    rw [h9, ← point_low h ht, ← loadHolds_mul_gen_pow, ptr_mul_gen]
    exact ClaimLay.getD_load mpt (by rw [point_length h]; omega)
  have a3987 : σ (.n (val% «verify_keccak» "low_tree")) = ptr (B + D.τ + 382) := by
    subst hσd; exact val_alloc h (.n (val% «verify_keccak» "low_tree"), .inl 30) (by simp [vkAllocs])
  have hT : ∀ t, 1 ≤ t → t ≤ 4 → ∀ i < 2 ^ t, LoadHolds rd (σ (.n (val% «verify_keccak» "low_tree"))) (2 ^ t - 2 + i)
      ((eqKernel (D.I.1.take t)).getD i 0) := by
    intro t h1 h2 i hi
    have hl : 4 ≤ D.I.1.length := by rw [I1_length h]
    rw [a3987, ← eqLevels_getD hl t h1 h2 i hi]
    refine ClaimLay.getD_load m3987 ?_
    rw [eqLevels_length hl]
    have : 2 ^ t ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) h2
    omega
  -- the calls' returns
  have hcg := calls_good h hσd
  have hw : ∀ j < 7, D.w B curE (1328 + j) = (D.sRets curE).getD j 0 := fun j hj ↦ w_s hj
  have hcur : ReadsAt rd (D.w B curE 1333) D.slices := by
    rw [show (1333 : ℕ) = 1328 + 5 from rfl, hw 5 (by norm_num), sRets,
      List.getD_append_right _ _ _ _ (by rw [(S_ok h).2]), (S_ok h).2]
    simp only [Nat.sub_self, List.getD_cons_zero, cL, ptr_mul_gen, ptr_mul_gen1]
    rw [show curE + D.lcur 12 + 2 * 6 + 1 + 2 * 4 + 2 * 6 = curE + D.lcur 12 + 33 by omega]
    exact msl
  obtain ⟨e3976, e3977, e3979, e3980, e4104, e4107, e4110, -, hpl, hcp, H⟩ :=
    vkIn_complete hσ hg hv (I1_length h) hlow hT hmuL hmu h.2.2.2.2.2.2.2.2.2.1 hcur
      (by rw [h10]; exact msl')
  have gA : ∀ a, Stmt.atom a ∈ vkInT → Good rd vkSt (D.w B curE) σ a := fun a h ↦ hg _ h
  have c4108 : σ (.n (val% «verify_keccak» "fs0@16~7")) = Guest.word 0 0 :=
    gA (.const (.n (val% «verify_keccak» "fs0@16~7")) (Guest.word 0 0)) (by simp [vkInT])
  have c4109 : σ (.n (val% «verify_keccak» "fs0@16~8")) = Guest.word 0 0 :=
    gA (.const (.n (val% «verify_keccak» "fs0@16~8")) (Guest.word 0 0)) (by simp [vkInT])
  refine ⟨by rw [e3976, h3699], e3977, by rw [e3979, h9], fun j hj ↦ (e3980 j hj).trans (w_i hj),
    e4104, by rw [e4107, h9, h6], by rw [c4108, word_zero], by rw [c4109, word_zero],
    fun j hj ↦ (e4110 j hj).trans (hw j hj), ?_, ?_, H⟩
  all_goals rw [List.map_congr_left (fun j hj ↦ hw j (by have := List.mem_range.1 hj; omega)),
    sRets_cap h] at hpl hcp
  all_goals rw [sF, (S_ok h).1]
  · exact hpl
  · exact hcp

/-- **The inputs' check and the return, on the layout.** -/
theorem fin_on (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) (h9 : σ (.n (val% «verify_keccak» "z_vals")) = ptr zvE)
    (h10 : σ (.n (val% «verify_keccak» "slices")) = ptr slE) (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (D.τ - 4)) (h201 : σ (.n (val% «verify_keccak» "claims")) = ptr (B + D.o201))
    (h4104 : σ (.n (val% «verify_keccak» "mu_at_low@16")) = multilinearEval D.L.1.mu D.I.1)
    (h4107 : σ (.n (val% «verify_keccak» "in_slot")) = ptr zvE * gen ^ 39 * gen ^ D.τ) (h4116 : σ (.n (val% «verify_keccak» "in_value")) = D.S.2.1)
    (h1251 : σ (.n (val% «verify_keccak» "fs0@15~11")) = ptr zvE * gen ^ 39) :
    σ (.n (val% «verify_keccak» "last_point")) = ptr (ls 11) ∧ σ (.n (val% «verify_keccak» "s81#1")) = 1 + gen ^ (D.τ - 4) ∧ σ (.n (val% «verify_keccak» "s81#2")) = 1 ∧
      σ (.n (val% «verify_keccak» "s81#4")) = ptr zvE * gen ^ 43 ∧
      ∀ {kret : List E → Prop}, kret [σ (.n (val% «verify_keccak» "nxt[8]@22")), σ (.n (val% «verify_keccak» "nxt[9]@22")), σ (.n (val% «verify_keccak» "nxt[10]@22")), σ (.n (val% «verify_keccak» "nxt[11]@22")),
        σ (.n (val% «verify_keccak» "nxt[12]@22")), σ (.n (val% «verify_keccak» "cursor@16")) * gen ^ 64, σ (.n (val% «verify_keccak» "x@2"))] →
        Stmt.HoldsList (fun _ _ _ ↦ True) rd σ vkFinT False kret := by
  have hτ1 := h.1
  have hσ : ∀ v, σ v = σ (.n v.idx) := by subst hσd; exact (val_good h).1
  have hg : ∀ st ∈ vkFinT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_right _ hst)
  have hrec := last_rec h hm
  rw [outWs_last h] at hrec
  have hL := hm.lay 11 (by norm_num)
  rw [layerBufs_eq] at hL
  have mpt := memL_entry hm.lin (b := zvE + qkeccakVarsCap) (ws := D.point) (by simp [lin])
  have msl := memL_entry hm.lin (b := slE) (ws := D.slices) (by simp [lin])
  have hpp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 266 (ptr (ls 11)) := by
    rw [h201]; simpa using hrec 2 (by norm_num)
  have hlc : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 268 (ptr (ls 11 + (D.layer 11).y + 77)) := by
    rw [h201]; simpa using hrec 4 (by norm_num)
  have hlp : LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) 267 (ptr (ls 11 + (D.layer 11).y + 88)) := by
    rw [h201]; simpa using hrec 3 (by norm_num)
  have hpt : ReadsAt rd (ptr (ls 11)) D.L.1.point := by
    rw [L1_point h]; exact memL_entry hL (by simp)
  have hloc : ReadsAt rd (ptr (ls 11 + (D.layer 11).y + 77)) ((D.layer 11).locPt (firstOf 11)) :=
    memL_entry hL (by simp)
  have hlanes : ReadsAt rd (ptr (ls 11 + (D.layer 11).y + 88))
      (lanesOut ((D.layer 11).locPt (firstOf 11)) ((D.layer 11).beta (firstOf 11)).1) :=
    memL_entry hL (by simp)
  have hslot : ReadsAt rd (σ (.n (val% «verify_keccak» "in_slot"))) D.S.1 := by
    rw [h4107]
    have := (readsAt_append.1 mpt).2
    rw [List.length_append, I1_length h, List.length_take, L_point h,
      show min (D.τ - 4) (D.τ - 3) = D.τ - 4 by omega, ptr_mul_gen,
      show zvE + qkeccakVarsCap + (4 + (D.τ - 4)) = zvE + 39 + D.τ by simp; omega] at this
    rwa [ptr_mul_gen, ptr_mul_gen]
  have hlocL := locPt_length h (by norm_num : 11 < 12)
  -- the check
  have hok := D.CL_ok h B ls (s := 12) le_rfl
  simp only [ClaimLay.Ok, CL, show firstOf 12 = 0 from rfl, show (0 : ℕ) = 1 ↔ False by decide,
    ↓reduceIte] at hok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hw⟩ := hok
  have hc12 : (D.layer 12).c = D.L.1 := by rw [L_eq h]; rfl
  rw [hc12] at hw
  have hdot := vk_in_check (τ := D.τ) (by omega) (L_point h) hlocL hw (S1_length h)
    h.2.2.2.2.2.2.2.2.2.1 (F := fun l ↦ ∑ m ∈ range 2,
      eqAt [D.L.1.point.getD (D.τ - 4) 0] m * eqAt D.S.1 (25 * (0 + m) + l))
    (Sh := fun r ↦ ∑ z ∈ range 64, D.slices.getD z 0 *
      eqAt (((D.layer 11).locPt (firstOf 11)).take 6) ((z + r) % 64))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (μ := 1) (one_mul _)
  rw [one_mul] at hdot
  have hchk := h.2.2.2.2.2.2.2.2.2.2.2
  rw [hdot] at hchk
  obtain ⟨e4977, e6580, e6581, e6583, H⟩ := vkFin_complete hσ hg (by omega) h17 hpp hpt (L_point h)
    hlc hloc hlocL hlp hlanes (lanesOut_length _ _) hslot (S1_length h) (by rw [h10]; exact msl)
    h.2.2.2.2.2.2.2.2.2.1 (by rw [h4104, h4116, ← hchk]) (by rw [h1251, h9])
  exact ⟨e4977, by rw [e6580, h17], e6581, by rw [e6583, h9], H⟩

end VkData

end
end LeanVM.Guest.B1.VerifySub

/-!
# The pointers, on the layout

`step_ptrs`: step `s` loads its claim's point's segment coordinate through `stepB s + 1` and, for a
later claim, its flips through each flip's first value; `fin_ptrs`: the inputs' check loads the last claim's
point, local point and lanes through `2244`, `2478`, `3647`. Each is a pointer into the claim's
buffers (`CL`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

namespace VkData

variable {D : VkData} {rd : Reader} {B curE chiE olE zvE slE tbE stE : ℕ} {ls : ℕ → ℕ}

/-- Word `k` of claim `s`'s record, through the claim records' pointer. -/
theorem rec_word (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {σ : Val}
    (h201 : σ (.n (val% «verify_keccak» "claims")) = ptr (B + D.o201)) {s : ℕ} (hs : s < 12) {k : ℕ} (hk : k < 22) :
    LoadHolds rd (σ (.n (val% «verify_keccak» "claims"))) (22 * s + k) ((D.CL B ls s).cw.getD k 0) := by
  have hcw := memL_entry (CL_mem h hm hs) (b := (D.CL B ls s).bclaim) (ws := (D.CL B ls s).cw)
    (by simp [ClaimLay.L])
  have hbc : (D.CL B ls s).bclaim = B + D.o201 + 22 * s := by cases s <;> rfl
  rw [hbc, ← ptr_mul_gen, ← h201] at hcw
  have := ClaimLay.getD_load hcw (k := k) (by rw [(D.CL_ok h B ls hs.le).1]; exact hk)
  exact (loadHolds_mul_gen_pow rd _ _ _ _).1 this

/-- **Step `s`'s pointers.** -/
theorem step_ptrs (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) {s : ℕ} (hs : s < 12)
    (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (D.τ - 4)) (h201 : σ (.n (val% «verify_keccak» "claims")) = ptr (B + D.o201)) :
    σ (.n (stepB s + 1)) = ptr (D.CL B ls s).bpp * gen ^ (D.τ - 4) ∧
    (s ≠ 0 → ∀ j < (iotaUsed s).length, σ (.n (stepB s + 6 + 2 * j)) = ptr (D.CL B ls s).bfl) := by
  have hg : ∀ st ∈ stepCore s (stepB s), GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    refine val_good' h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (mem_steps s hs st ?_)))))
    rw [stepT_split]; exact List.mem_append_left _ hst
  have gA : ∀ a, Stmt.atom a ∈ stepCore s (stepB s) → Good rd vkSt (D.w B curE) σ a :=
    fun a h ↦ hg _ h
  have mA : ∀ a ∈ [Atom.load (.n (stepB s)) (.n (val% «verify_keccak» "claims")) (22 * s + 2),
      .mul (.n (stepB s + 1)) (.n (stepB s)) (.n (val% «verify_keccak» "pack_g"))], Stmt.atom a ∈ stepCore s (stepB s) := by
    intro a ha
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp
  obtain ⟨k1, -, -, k5, -⟩ := step_ker s hs
  obtain ⟨-, -, -, -, -, h2, -, -, -, hw⟩ := D.CL_ok h B ls hs.le
  obtain ⟨-, hbB, -⟩ := step_bounds s hs
  have e0 : σ (.n (stepB s)) = ptr (D.CL B ls s).bpp := by
    have := rec_word h hm h201 hs (k := 2) (by norm_num)
    rw [h2] at this
    exact load_val (gA _ (mA _ (by simp))) (not_mem_of_noneIn k1 _ (by simp)) this
  have m1 := mulG (by omega) (by omega) (gA _ (mA (.mul (.n (stepB s + 1)) (.n (stepB s)) (.n (val% «verify_keccak» "pack_g")))
    (by simp)))
  refine ⟨by rw [m1, e0, h17], fun hs0 j hj ↦ ?_⟩
  have hf0 : firstOf s = 0 := by unfold firstOf; split <;> omega
  simp only [hf0, show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte] at hw
  obtain ⟨-, h5, -, -⟩ := hw
  have m0 : Stmt.atom (.load (.n (stepB s + 6 + 2 * j)) (.n (val% «verify_keccak» "claims")) (22 * s + 5)) ∈
      flipsT s (stepB s + 6) := by
    simp only [flipsT, List.mem_flatten, List.mem_map, List.mem_range]
    exact ⟨_, ⟨j, hj, rfl⟩, by simp [flipT, hs0, flipSz]⟩
  have l5 := rec_word h hm h201 hs (k := 5) (by norm_num)
  rw [h5] at l5
  exact load_val (w := D.w B curE) (hg _ (mem_stepCoreF m0))
    (not_mem_of_noneIn k5 _ (load_mem_resid m0)) l5

/-- **The inputs' check's pointers.** -/
theorem fin_ptrs (h : D.Ok) (hm : D.Mem rd B curE chiE olE zvE slE tbE ls) {σ : Val}
    (hσd : σ = D.val rd B curE chiE olE zvE slE tbE stE) (h17 : σ (.n (val% «verify_keccak» "pack_g")) = gen ^ (D.τ - 4))
    (h201 : σ (.n (val% «verify_keccak» "claims")) = ptr (B + D.o201)) :
    σ (.n (val% «verify_keccak» "s72#0")) = ptr (ls 11) * gen ^ (D.τ - 4) ∧
      σ (.n (val% «verify_keccak» "last_local")) = ptr (ls 11 + (D.layer 11).y + 77) ∧
      σ (.n (val% «verify_keccak» "last_lanes")) = ptr (ls 11 + (D.layer 11).y + 88) := by
  have hg : ∀ st ∈ vkFinT, GoodS rd vkSt (D.w B curE) σ st := fun st hst ↦ by
    subst hσd
    exact val_good' h (List.mem_append_right _ hst)
  have gA : ∀ a, Stmt.atom a ∈ vkFinT → Good rd vkSt (D.w B curE) σ a := fun a h ↦ hg _ h
  have k1 := vk_ker.2.2.2.1
  have hrec := last_rec h hm
  rw [outWs_last h, ← h201] at hrec
  have e4977 : σ (.n (val% «verify_keccak» "last_point")) = ptr (ls 11) :=
    load_val (gA (.load (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "claims")) 266) (by simp [vkFinT])) (not_mem_of_noneIn k1 _ (by simp))
      (by simpa using hrec 2 (by norm_num))
  have m4978 := mulG (by norm_num) (by norm_num)
    (gA (.mul (.n (val% «verify_keccak» "s72#0")) (.n (val% «verify_keccak» "last_point")) (.n (val% «verify_keccak» "pack_g"))) (by simp [vkFinT]))
  refine ⟨by rw [m4978, e4977, h17], ?_, ?_⟩
  · exact load_val (gA (.load (.n (val% «verify_keccak» "last_local")) (.n (val% «verify_keccak» "claims")) 268) (by simp [vkFinT]))
      (not_mem_of_noneIn k1 _ (by simp)) (by simpa using hrec 4 (by norm_num))
  · exact load_val (gA (.load (.n (val% «verify_keccak» "last_lanes")) (.n (val% «verify_keccak» "claims")) 267) (by simp [vkFinT]))
      (not_mem_of_noneIn k1 _ (by simp)) (by simpa using hrec 3 (by norm_num))

end VkData

end
end LeanVM.Guest.B1.VerifySub
